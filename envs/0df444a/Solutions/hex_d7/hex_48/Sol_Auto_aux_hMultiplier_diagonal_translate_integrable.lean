-- Prove2me | solution 1 for Auto.aux_hMultiplier_diagonal_translate_integrable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T19:05:42.902128+00:00
-- url     : https://prove2.me/submissions/1765dc28-24d7-4dc6-a895-94280636cde1

module
public import Definitions.hex_d9.hex_b0.Def_LeanNct_Auto_MainArgument_SandwichKernel
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Theorems.hex_4a.hex_bf.Thm_Auto_hMultiplier_memDoubleSequence
public import Theorems.hex_f3.hex_6b.Thm_Auto_MemW0_aux_memW0_slice_of_addHaar
public import Theorems.hex_85.hex_74.Thm_Auto_aux_memW0_comp_continuousLinearEquiv
public import Theorems.hex_84.hex_15.Thm_Auto_aux_memW0_integrable_of_addHaar


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Topology Metric
open scoped BigOperators ENNReal Real FourierTransform RealInnerProductSpace Convolution
noncomputable section
namespace Auto
theorem _root_.solution
    {n : ℕ} (γ : GeometricParameters n) (i : Fin γ.k) (j : ℤ) (v : RealPlane) :
    Integrable (fun p : ℝ => hMultiplier γ i j (v.1 - p, v.2 - p)) := by
  let S : RealPlane → ℝ := hMultiplier γ i j ∘ aux_diagonalShear
  have hS : MemW0 S := by
    exact Auto.aux_memW0_comp_continuousLinearEquiv
      (hMultiplier_memDoubleSequence γ i j) aux_diagonalShear
  have hG : MemW0 (fun q : ℝ => hMultiplier γ i j ((v.1 - v.2) + q, q)) := by
    simpa [S, Function.comp_def, aux_diagonalShear] using
      hS.aux_memW0_slice_of_addHaar (v.1 - v.2)
  have hGint : Integrable (fun q : ℝ => hMultiplier γ i j ((v.1 - v.2) + q, q)) :=
    Auto.aux_memW0_integrable_of_addHaar hG
  have hmp : MeasurePreserving (fun p : ℝ => v.2 - p) volume volume := by
    convert (Measure.measurePreserving_neg (volume : Measure ℝ)).comp
      (measurePreserving_sub_right (volume : Measure ℝ) v.2) using 1
    funext p
    simp only [Function.comp_apply]
    change v.2 - p = -(p - v.2)
    ring
  have hcomp := hmp.integrable_comp_of_integrable hGint
  convert hcomp using 1
  funext p
  dsimp
  ring_nf
end Auto
