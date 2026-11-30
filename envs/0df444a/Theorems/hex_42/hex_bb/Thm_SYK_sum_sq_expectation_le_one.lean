-- Prove2me | Theorems.hex_42.hex_bb.Thm_SYK_sum_sq_expectation_le_one
-- name    : SYK.sum_sq_expectation_le_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:04:25.593028+00:00
-- url     : https://prove2.me/theorems/42bb83ce-671b-5042-9066-71a57279b7da
-- title:
--   SYK: sum sq expectation le one
-- statement:
--   The SYK construction uses the sum sq expectation le one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/SuperConcentration/DensityMatrix.lean#L56-L113
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/SuperConcentration/DensityMatrix.lean#L56-L113

module
public import Definitions.hex_3b.hex_e3.Def_SYK_Model_FiniteDimensionalGibbs
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.Matrix.Normed
public import Definitions.hex_ca.hex_bc.Def_SYK_SuperConcentration_DensityMatrix
set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators ComplexOrder ENNReal NNReal
open scoped Matrix.Norms.Operator
open SYK
variable {ι d : Type*} [Fintype ι] [Fintype d] [DecidableEq d]

theorem SYK.sum_sq_expectation_le_one
    (ρ : Matrix d d ℂ) (A : ι → Matrix d d ℂ)
    (hρ : IsDensityMatrix ρ)
    (hstar : ∀ i, star (A i) = A i)
    (hsq : ∀ i, A i * A i = 1)
    (hanti : ∀ i j, i ≠ j → A i * A j = -(A j * A i)) :
    ∑ i, ‖expectation ρ (A i)‖ ^ 2 ≤ 1 := by sorry
