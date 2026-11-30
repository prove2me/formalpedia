-- Prove2me | Theorems.hex_10.hex_e6.Thm_SYK_syk_sum_sq_expectation_le
-- name    : SYK.syk_sum_sq_expectation_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:07:01.384487+00:00
-- url     : https://prove2.me/theorems/10e6e589-18b5-530d-b419-b43b66114cb0
-- title:
--   SYK: syk sum sq expectation le
-- statement:
--   The SYK construction uses the syk sum sq expectation le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/SuperConcentration/MajoranaBound.lean#L166-L200
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/SuperConcentration/MajoranaBound.lean#L166-L200

module
public import Definitions.hex_67.hex_b4.Def_SYK_Model_Majorana
public import Definitions.hex_3b.hex_e3.Def_SYK_Model_FiniteDimensionalGibbs
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Definitions.hex_ca.hex_bc.Def_SYK_SuperConcentration_DensityMatrix
public import Mathlib.Analysis.Matrix.Normed
public import Definitions.hex_d5.hex_5d.Def_SYK_SuperConcentration_MajoranaBound
set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators ComplexOrder ENNReal NNReal
open scoped Matrix.Norms.Operator
open SYK
variable {N q : ℕ} {d : Type*} [Fintype d] [DecidableEq d]

theorem SYK.syk_sum_sq_expectation_le
    (hq0 : 0 < q) (hq : Even q)
    (M : MajoranaSystem N (Matrix d d ℂ))
    (ρ : Matrix d d ℂ) (hρ : IsDensityMatrix ρ) :
    ∑ I : InteractionIndex N q,
        ‖expectation ρ (M.interactionOperator I)‖ ^ 2 ≤
      (Nat.choose N (q - 1) : ℝ) / q := by sorry
