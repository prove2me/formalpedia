-- Prove2me | solution 1 for Auto.aux_standardBumpComplex_memW0
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:11:02.298179+00:00
-- url     : https://prove2.me/submissions/0905d103-76b1-4102-959d-873a6fb8b6a6

module
public import Definitions.hex_d9.hex_b0.Def_LeanNct_Auto_MainArgument_SandwichKernel
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Theorems.hex_97.hex_11.Thm_Auto_aux_standardBump_memW0

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Topology Metric
open scoped BigOperators ENNReal Real FourierTransform RealInnerProductSpace Convolution
noncomputable section
namespace Auto
theorem _root_.solution : MemW0 (fun x : ℝ => (standardBump x : ℂ)) := by
  refine ⟨Complex.continuous_ofReal.comp aux_standardBump_memW0.1, ?_⟩
  have hEnvelope : wienerEnvelope (fun x : ℝ => (standardBump x : ℂ)) 1 =
      wienerEnvelope standardBump 1 := by
    funext x
    simp [wienerEnvelope, Real.norm_eq_abs]
  rw [hEnvelope]
  exact aux_standardBump_memW0.2
end Auto
