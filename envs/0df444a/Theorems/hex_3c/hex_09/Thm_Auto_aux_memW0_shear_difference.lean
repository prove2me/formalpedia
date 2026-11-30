-- Prove2me | Theorems.hex_3c.hex_09.Thm_Auto_aux_memW0_shear_difference
-- name    : Auto.aux_memW0_shear_difference
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:23:15.863568+00:00
-- url     : https://prove2.me/theorems/3c09f881-d973-5ac1-9f17-5aadeb72010e
-- title:
--   Auto: aux mem W0 shear difference
-- statement:
--   A jointly integrable shear difference for the approximate-identity argument.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L441-L457
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L441-L457

module
public import Definitions.hex_d9.hex_b0.Def_LeanNct_Auto_MainArgument_SandwichKernel
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Topology Metric
open scoped BigOperators ENNReal Real FourierTransform RealInnerProductSpace Convolution
noncomputable section

theorem Auto.aux_memW0_shear_difference
    {f : RealPlane → ℝ} (hf : MemW0 f) (t : ℝ) :
    MemW0 (fun z : RealPlane × ℝ =>
      standardBump z.2 * (f (z.1 - z.2 • (t, t)) - f z.1)) := by sorry
