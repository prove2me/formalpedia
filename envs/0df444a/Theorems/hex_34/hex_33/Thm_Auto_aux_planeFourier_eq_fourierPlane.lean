-- Prove2me | Theorems.hex_34.hex_33.Thm_Auto_aux_planeFourier_eq_fourierPlane
-- name    : Auto.aux_planeFourier_eq_fourierPlane
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:59:33.939131+00:00
-- url     : https://prove2.me/theorems/3433978a-4f25-5b09-9a0e-87c6c83339aa
-- title:
--   Auto: aux plane Fourier eq fourier Plane
-- statement:
--   The Auto construction uses the aux plane Fourier eq fourier Plane property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L4032-L4055
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L4032-L4055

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

theorem Auto.aux_planeFourier_eq_fourierPlane (M : RealPlane → ℝ) (xi eta : ℝ) :
    aux_planeFourier M (WithLp.toLp 2 ![xi, eta]) =
      aux_fourierPlane M (xi, eta) := by sorry
