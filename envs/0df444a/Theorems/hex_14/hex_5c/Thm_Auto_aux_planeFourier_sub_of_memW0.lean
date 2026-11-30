-- Prove2me | Theorems.hex_14.hex_5c.Thm_Auto_aux_planeFourier_sub_of_memW0
-- name    : Auto.aux_planeFourier_sub_of_memW0
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:33:42.245902+00:00
-- url     : https://prove2.me/theorems/145c113c-d403-5453-9b36-5723a8c0bea0
-- title:
--   Auto: aux plane Fourier sub of mem W0
-- statement:
--   The Auto construction uses the aux plane Fourier sub of mem W0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L2763-L2778
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L2763-L2778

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

theorem Auto.aux_planeFourier_sub_of_memW0 (M N : RealPlane → ℝ)
    (hM : MemW0 M) (hN : MemW0 N) (xi : EuclideanSpace ℝ (Fin 2)) :
    aux_planeFourier (fun v => M v - N v) xi =
      aux_planeFourier M xi - aux_planeFourier N xi := by sorry
