# Where Lean is used beyond a first proof

The Pythagorean theorem is a good first exercise because everybody knows the
answer already, so all of the attention goes to how the proof is checked. In
practice the same machinery is used where an error is expensive, dangerous, or
simply impossible to find by testing.

## Research mathematics

Large parts of modern mathematics have been formalised in proof assistants, and
Lean with Mathlib is where much of that work now happens.

* The Liquid Tensor Experiment (2021-2022) checked a central theorem of Peter
  Scholze's work on condensed mathematics. Scholze proposed it as a challenge
  to the formalisation community; it was completed in Lean.
* The formal proof of the sphere eversion theorem (Smale's theorem that the
  sphere can be turned inside out) was completed in Lean by Patrick Massot and
  collaborators.
* The Flyspeck project formally verified Thomas Hales' proof of the Kepler
  conjecture, one of the largest formalisation efforts ever finished. It was
  carried out in HOL Light and Isabelle, two other proof assistants.
* The Fermat's Last Theorem formalisation project, led by Kevin Buzzard, aims to
  formalise the proof of Fermat's Last Theorem in Lean 4 using Mathlib.
* Mathlib itself, with over a million lines of code and contributions from
  hundreds of mathematicians, is one of the largest collaborative efforts in the
  history of mathematics.

## Software and hardware verification

Ordinary testing checks a finite number of cases. A proof covers all of them.

* CompCert is a compiler for C whose optimisations are proved correct in Coq, so
  that a compiled program behaves as the source program says.
* seL4 is a microkernel with a machine-checked functional correctness proof, in
  Isabelle/HOL.
* Companies and research groups use Lean and other assistants to verify
  compilers, distributed protocols, smart contracts and parts of operating
  systems. Lean 4 is also used as a programming language in its own right, which
  makes it possible to write the verified program and the proof of it in the
  same language.

## Cryptography and security

Cryptographic code must be correct in a very strong sense: a single wrong carry
breaks everything, and testing cannot cover all inputs.

* HACL* is a library of verified cryptographic primitives, used in Firefox and
  in other widely deployed software.
* Fiat-Crypto generates elliptic curve arithmetic together with a proof that
  the generated code computes the intended mathematical function.
* Both were developed with proof assistants (F* and Coq). The same style of work
  is done in Lean, for example on verified arithmetic and on formalised
  cryptographic assumptions.

## Mathematics for artificial intelligence

Machine learning needs data made of statements and proofs, and proof assistants
provide it in a form a program can check automatically.

* AlphaProof, developed by Google DeepMind, reached silver-medal standard at the
  International Mathematical Olympiad in 2024 by producing Lean proofs that were
  then checked.
* Benchmarks such as miniF2F and PutnamBench consist of formal statements whose
  proofs are machine-checked, which lets researchers measure whether an AI
  system has produced a real proof rather than something that merely looks like
  one.
* Tools such as LeanDojo connect Lean to machine learning, providing
  environments where a model can attempt proofs and receive a reliable signal
  about whether the attempt succeeded.
* Because the kernel decides, a generated proof is either correct or rejected.
  That closes the loop between a language model and mathematical truth in a way
  that natural language proofs cannot.

## Education

A proof assistant gives a student immediate, unambiguous feedback.

* Courses at Imperial College London and elsewhere teach mathematics by having
  students formalise definitions and proofs in Lean. Kevin Buzzard's Xena
  project produced teaching material on this basis.
* Exercises can be set so that the checker itself decides whether the answer is
  right, and so that a wrong answer comes with the exact step that fails.
* The same property helps textbook writers and examiners: a formal version of a
  theorem cannot silently rely on a picture.

## Industry

* Jane Street uses Lean for parts of its trading infrastructure and for
  reasoning about the systems it runs.
* Amazon and Microsoft have research groups working on automated reasoning and
  on verified systems, and Lean's creator, Leonardo de Moura, developed it at
  Microsoft Research.
* Standard Chartered, and several other financial and technology firms, have
  sponsored or funded Mathlib and Lean work, because a checked library of
  mathematics is infrastructure they can build on.

## What the exercise in this repository shares with all of that

The Pythagorean theorem is small, but the shape of the work is the same:
choose a precise formulation, state what is being assumed, prove the lemmas
that carry the weight, and let a small trusted kernel confirm that the result
follows. The distance between this file and a verified compiler or a formalised
research theorem is mostly scale.

## Sources

The claims above are standard, and each project named has a public site or
paper. For a starting point:

* Lean and Mathlib: <https://lean-lang.org> and <https://leanprover-community.github.io>
* Liquid Tensor Experiment: <https://leanprover-community.github.io/blog/posts/lte-final/>
* Flyspeck: <https://github.com/flyspeck/flyspeck>
* CompCert: <https://compcert.org>
* seL4: <https://sel4.systems>
* HACL*: <https://hacl-star.github.io>
* Fiat-Crypto: <https://github.com/mit-plv/fiat-crypto>
* AlphaProof and the IMO 2024 results: <https://deepmind.google/discover/blog/ai-solves-imo-problems-at-silver-medal-level/>
* miniF2F: <https://github.com/openai/miniF2F>
* LeanDojo: <https://leandojo.org>
