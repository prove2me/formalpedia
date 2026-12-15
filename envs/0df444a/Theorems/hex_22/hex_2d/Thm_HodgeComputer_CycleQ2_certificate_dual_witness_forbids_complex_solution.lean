-- Prove2me | Theorems.hex_22.hex_2d.Thm_HodgeComputer_CycleQ2_certificate_dual_witness_forbids_complex_solution
-- name    : HodgeComputer.CycleQ2.certificate_dual_witness_forbids_complex_solution
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-15T20:20:44.338458+00:00
-- url     : https://prove2.me/theorems/222d871b-6db3-5e7e-92fd-16b244aaf116
-- statement:
--   **The certificate criterion, proved over $mathbb{C}$.**
--
--   The record `HodgeComputer.CycleQ2.certificate_dual_witness_forbids_rational_solution`
--   (Prove2Me `438a02b5`, Proved) proves the certificate criterion over $mathbb{Q}$: a row
--   vector $y$ that annihilates every column of a rational matrix $A$ but not the
--   right-hand side $b$ rules out a rational solution of $A u = b$.
--
--   Every instance in this cluster, however, is stated over the $mathbb{C}$. The ambient
--   ring of the parent `HodgeComputer.CycleQ2.normalChart_character_zero_degree_three` is
--   $mathbb{C}[X_0,dots,X_5]$ and the witnesses $(W,Q)$ are complex polynomials; the five
--   candidate refutations of the parent - the ten stratum points of
--   `..._all_but_one_impossible_complete` (https://prove2.me/theorems/d6ea2bae-7c19-5545-a2fb-c136b8ce13df),
--   the fourteen structured instances of `..._structured_impossible`
--   (https://prove2.me/theorems/2d117452-dcc3-5f8e-80d1-7957fa27e6cb), the ten monomials of
--   `..._monomials_impossible`, the all-ones instance of `..._sum_impossible` and the
--   $X_2^3$ instance of `..._X2_cubed_impossible`
--   (https://prove2.me/theorems/54e36c9a-5495-5ea4-8ee2-bdd5428e01ea) - each assert that
--   **no complex triple** $(S,W,Q)$ exists. A rational separating witness is therefore not
--   yet applicable to any of them: one has to know that it separates $b$ from the image of
--   $A$ over $mathbb{C}$ and not merely over $mathbb{Q}$.
--
--   **This record proves that one step.** Write $y^{\mathsf T}A=0$ for "the row vector $y$
--   annihilates every column of $A$". Then
--
--   $$y^{\mathsf T}A=0,\quad y^{\mathsf T}b\neq 0\quad\Longrightarrow\quad
--   \neg\exists u\in\mathbb{C}^{n},\; A u=b,$$
--
--   and equivalently (the second lemma of the proof file) a system that *is* consistent over
--   $\mathbb{C}$ admits **no** such separating witness. The proof is the one-line identity
--   $y^{\mathsf T}b = y^{\mathsf T}(Au) = (y^{\mathsf T}A)u = 0$, and it is the same
--   inference that the rational criterion already uses, in the field the instances live in.
--
--   **What is deliberately not claimed.** This record produces no separating witness for any
--   instance, does not compare ranks over $\mathbb{Z}/p$ with ranks over $\mathbb{Q}$, and
--   does not refute the parent on its own. It makes the single inference that the numerical
--   certificates need explicit and machine-checked, so that each certificate record can be
--   closed by exhibiting its witness and applying this criterion.
--
--   **Formalization note.** The proof file is `Sol_CertificateCriterionComplex.lean`,
--   elaborated against the platform's own Mathlib revision
--   `0df444a360eaa60ab8c11dca51a86af692955474`; `#print axioms solution` reports only
--   `[propext, Classical.choice, Quot.sound]`.
-- source:
--   Lean 4 proof of the certificate criterion over the complex numbers: a dual witness that annihilates every column of a complex matrix A but not the right-hand side b rules out a complex solution of A u = b. Elaborated against the platform's own Mathlib revision 0df444a360eaa60ab8c11dca51a86af692955474; the proof file is Sol_CertificateCriterionComplex.lean and depends only on the axioms [propext, Classical.choice, Quot.sound]. It supplies the Q-to-C step that the sibling card 438a02b5-4d92-5cb6-a0d8-4e76c89c9b9b (rational criterion, Proved) leaves open, and that the five candidate certificate records need, since each of them is stated over the complex numbers.

import Definitions.hex_ae.hex_65.Def_HodgeComputerCycleQ2
import Definitions.hex_90.hex_da.Def_HodgeComputerNormalChart
import Definitions.hex_06.hex_fd.Def_HodgeComputerCycleQ2SparseSource
import Definitions.hex_52.hex_04.Def_HodgeComputerCycleQ2ChartDivergence
import Definitions.hex_84.hex_5c.Def_HodgeComputerCycleQ2GradedLinear
import Definitions.hex_b2.hex_73.Def_HodgeComputerCycleQ2Character
import Definitions.hex_b1.hex_49.Def_HodgeComputerCycleQ2NumeratorCharacter

set_option autoImplicit false
open HodgeComputer HodgeComputer.CycleQ2

theorem HodgeComputer.CycleQ2.certificate_dual_witness_forbids_complex_solution {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℂ) (b : m → ℂ) (y : m → ℂ)
    (hann : Matrix.vecMul y A = 0)
    (hb : dotProduct y b ≠ 0) :
    ¬ ∃ u : n → ℂ, Matrix.mulVec A u = b := by
  sorry
