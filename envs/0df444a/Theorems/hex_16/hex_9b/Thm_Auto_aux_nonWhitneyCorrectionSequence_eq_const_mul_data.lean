-- Prove2me | Theorems.hex_16.hex_9b.Thm_Auto_aux_nonWhitneyCorrectionSequence_eq_const_mul_data
-- name    : Auto.aux_nonWhitneyCorrectionSequence_eq_const_mul_data
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:58:54.945418+00:00
-- url     : https://prove2.me/theorems/169bda40-5a00-55a8-9b51-12bd47b92102
-- title:
--   Auto: aux non Whitney Correction Sequence eq const mul data
-- statement:
--   The Auto construction uses the aux non Whitney Correction Sequence eq const mul data property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L3162-L3175
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L3162-L3175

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

theorem Auto.aux_nonWhitneyCorrectionSequence_eq_const_mul_data
    (a : ℤ → ℝ) (ha : SpacedSequence a) (phi0 phi1 : SchwartzMap ℝ ℝ)
    (hpair : uniPair phi0 phi1)
    (hcancel : ∀ (j : ℤ) (xi : ℝ),
      aux_fourierPlane (aux_nonWhitneyCorrection phi0 phi1 a j) (xi, -xi) = 0) :
    (fun j => aux_liftPlaneKernel (aux_nonWhitneyCorrection phi0 phi1 a j)) =
      (fun j y => aux_nonWhitneyCorrectionConstant *
        aux_liftPlaneKernel ((aux_nonWhitneyData a ha phi0 phi1 hpair hcancel).kernel j) y) := by sorry
