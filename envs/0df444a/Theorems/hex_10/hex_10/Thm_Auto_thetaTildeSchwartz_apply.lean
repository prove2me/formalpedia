-- Prove2me | Theorems.hex_10.hex_10.Thm_Auto_thetaTildeSchwartz_apply
-- name    : Auto.thetaTildeSchwartz_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:22:54.277168+00:00
-- url     : https://prove2.me/theorems/10102776-d1f5-4688-a942-fd626932e55a
-- title:
--   Auto: theta Tilde Schwartz apply
-- statement:
--   thetaTildeSchwartz has the raw primitive as its coercion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L4837-L4839
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L4837-L4839

module
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Set
open scoped BigOperators FourierTransform Real ENNReal DomAddAct Convolution
noncomputable section

theorem Auto.thetaTildeSchwartz_apply (b : windowBasedBumpFunctions) (x : ℝ) :
    thetaTildeSchwartz b x = windowBasedBumpFunctions.thetaTilde b x := by sorry
