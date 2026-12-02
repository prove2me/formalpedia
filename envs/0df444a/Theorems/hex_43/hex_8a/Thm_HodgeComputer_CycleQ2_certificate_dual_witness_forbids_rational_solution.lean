-- Prove2me | Theorems.hex_43.hex_8a.Thm_HodgeComputer_CycleQ2_certificate_dual_witness_forbids_rational_solution
-- name    : HodgeComputer.CycleQ2.certificate_dual_witness_forbids_rational_solution
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-02T05:36:28.212082+00:00
-- url     : https://prove2.me/theorems/438a02b5-4d92-5cb6-a0d8-4e76c89c9b9b
-- statement:
--   **The certificate criterion, proved over $\mathbb{Q}$.**
--
--   The parent `HodgeComputer.CycleQ2.normalChart_character_zero_degree_three` asks for a
--   triple $(S,W,Q)$.  For a *fixed* denominator $S$ the parent's equation is **linear**
--   in the numerators $(W,Q)$, so the question "do numerators exist for this $S$?" is a
--   linear consistency question over $\mathbb{Q}$.  After clearing denominators and
--   reducing modulo $F^2$ it takes the form
--
--   $$A_S u = b_S,$$
--
--   a rational system with $2516$ columns.
--
--   Every certificate record of this collection refutes the parent for a given denominator
--   by exhibiting, numerically, that $b_S$ is **not** in the image of $A_S$: the ten
--   stratum points of
--   `HodgeComputer.CycleQ2.normalChart_character_zero_degree_three_all_but_one_impossible_complete` (https://prove2.me/theorems/d6ea2bae-7c19-5545-a2fb-c136b8ce13df),
--   the fourteen structured instances of
--   `HodgeComputer.CycleQ2.normalChart_character_zero_degree_three_structured_impossible` (https://prove2.me/theorems/2d117452-dcc3-5f8e-80d1-7957fa27e6cb),
--   and the partial closure
--   `HodgeComputer.CycleQ2.normalChart_degree_three_monomials_are_legal_modulo_coprimality`.
--
--   **This record proves the logical step those certificates rely on.**  Write
--   $y^{\mathsf T}A=0$ for "the row vector $y$ annihilates every column of $A$" and
--   $y^{\mathsf T}b\neq 0$ for "it does not annihilate the right-hand side".  Then
--
--   $$y^{\mathsf T}A=0,\quad y^{\mathsf T}b\neq 0\quad\Longrightarrow\quad
--   \neg\exists u\in\mathbb{Q}^{2516},\; A_S u=b_S,$$
--
--   and equivalently (the second lemma of the proof file) a system that *is* consistent
--   over $\mathbb{Q}$ admits **no** such separating witness.  This is the $\mathbb{Q}$-side
--   inference of the certificate method: a witness that separates $b$ from the image of $A$
--   rules the system out over $\mathbb{Q}$.
--
--   **What is deliberately not claimed.**  The modular step itself is *not* part of this
--   record: that $\operatorname{rank}_{\mathbb{F}_p}[A\mid b]>\operatorname{rank}_{\mathbb{F}_p}A$
--   forces $\operatorname{rank}_{\mathbb{Q}}[A\mid b]>\operatorname{rank}_{\mathbb{Q}}A$ needs the
--   integral structure of $A$ and $b$ and a comparison of ranks over $\mathbb{Z}/p$ and over
--   $\mathbb{Q}$.  That comparison is the numerical content of the certificate records and
--   is not formalised here.  Nor does this record refute the parent on its own: it makes the
--   criterion used by those refutations explicit and checkable.
--
--   **Proof.**  If $Au=b$, then $y^{\mathsf T}b=y^{\mathsf T}(Au)=(y^{\mathsf T}A)u=0$,
--   contradicting $y^{\mathsf T}b\neq 0$.  In Lean this is `Matrix.dotProduct_mulVec`
--   (associating the dot product of a `mulVec` to the left), `Matrix.vecMul`, and the
--   @[simp] lemma `dotProduct_zero`.  The proof file is `Sol_CertificateCriterion.lean`.
-- source:
--   Lean 4 proof, elaborated against the platform's own Mathlib revision 0df444a360eaa60ab8c11dca51a86af692955474.  The proof file is Sol_CertificateCriterion.lean.  The record formalises the criterion used numerically by the certificate records https://prove2.me/theorems/d6ea2bae-7c19-5545-a2fb-c136b8ce13df and https://prove2.me/theorems/2d117452-dcc3-5f8e-80d1-7957fa27e6cb for the parent https://prove2.me/theorems/127a2775-eb46-4bc2-ba17-a4373cc73077.  The modular rank comparison is not claimed.

import Definitions.hex_ae.hex_65.Def_HodgeComputerCycleQ2
import Definitions.hex_90.hex_da.Def_HodgeComputerNormalChart
import Definitions.hex_06.hex_fd.Def_HodgeComputerCycleQ2SparseSource
import Definitions.hex_52.hex_04.Def_HodgeComputerCycleQ2ChartDivergence
import Definitions.hex_84.hex_5c.Def_HodgeComputerCycleQ2GradedLinear
import Definitions.hex_b2.hex_73.Def_HodgeComputerCycleQ2Character
import Definitions.hex_b1.hex_49.Def_HodgeComputerCycleQ2NumeratorCharacter

set_option autoImplicit false
open HodgeComputer HodgeComputer.CycleQ2

theorem HodgeComputer.CycleQ2.certificate_dual_witness_forbids_rational_solution  {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℚ) (b : m → ℚ) (y : m → ℚ)
    (hann : Matrix.vecMul y A = 0)
    (hb : dotProduct y b ≠ 0) :
    ¬ ∃ u : n → ℚ, Matrix.mulVec A u = b := by
  sorry
