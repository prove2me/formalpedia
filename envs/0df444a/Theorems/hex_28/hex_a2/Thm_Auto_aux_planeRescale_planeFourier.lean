-- Prove2me | Theorems.hex_28.hex_a2.Thm_Auto_aux_planeRescale_planeFourier
-- name    : Auto.aux_planeRescale_planeFourier
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:59:28.571034+00:00
-- url     : https://prove2.me/theorems/28a29d0e-0836-597d-bf6b-bf3e15628006
-- title:
--   Auto: aux plane Rescale plane Fourier
-- statement:
--   The Auto construction uses the aux plane Rescale plane Fourier property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L3992-L4030
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L3992-L4030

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

theorem Auto.aux_planeRescale_planeFourier (t : ℝ) (ht : 0 < t)
    (Psi : RealPlane → ℝ) (xi : EuclideanSpace ℝ (Fin 2)) :
    aux_planeFourier (aux_planeRescale t Psi) xi =
      aux_planeFourier Psi (t • xi) := by sorry
