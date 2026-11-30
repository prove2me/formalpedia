-- Prove2me | Theorems.hex_06.hex_36.Thm_Auto_aux_leftBumpOneShort_integral_comp_inv_hasDeriv
-- name    : Auto.aux_leftBumpOneShort_integral_comp_inv_hasDeriv
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:09:05.733391+00:00
-- url     : https://prove2.me/theorems/0636ae55-16a2-5770-86bf-3a633d7d6577
-- title:
--   Auto: aux left Bump One Short integral comp inv has Deriv
-- statement:
--   The Auto construction uses the aux left Bump One Short integral comp inv has Deriv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L6105-L6164
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L6105-L6164

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section

theorem Auto.aux_leftBumpOneShort_integral_comp_inv_hasDeriv
    (H : ℝ → ℂ) (hH : ContDiff ℝ 2 H) (C : ℝ)
    (hHbound : ∀ y : ℝ, ‖deriv H y‖ ≤ C) (x : ℝ) :
    HasDerivAt
      (fun z : ℝ => ∫ t : ℝ in Icc (1 : ℝ) 2,
        H (t * z) * ((t⁻¹ : ℝ) : ℂ))
      (∫ t : ℝ in Icc (1 : ℝ) 2, deriv H (t * x)) x := by sorry
