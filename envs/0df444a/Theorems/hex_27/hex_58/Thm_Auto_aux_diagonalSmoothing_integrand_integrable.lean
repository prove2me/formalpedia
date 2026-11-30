-- Prove2me | Theorems.hex_27.hex_58.Thm_Auto_aux_diagonalSmoothing_integrand_integrable
-- name    : Auto.aux_diagonalSmoothing_integrand_integrable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:56:04.078371+00:00
-- url     : https://prove2.me/theorems/27580096-79ca-59ad-84a5-ccd6e63ed124
-- title:
--   Auto: aux diagonal Smoothing integrand integrable
-- statement:
--   The Auto construction uses the aux diagonal Smoothing integrand integrable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L1428-L1441
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L1428-L1441

module
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real Convolution RealInnerProductSpace
noncomputable section

theorem Auto.aux_diagonalSmoothing_integrand_integrable
    (M : RealPlane → ℝ) (hM : MemW0 M) (v : RealPlane)
    {t : ℝ} (ht : 0 < t) :
    Integrable (fun p : ℝ => M (v.1 - p, v.2 - p) * standardBumpRescale t p) := by sorry
