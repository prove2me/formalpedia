-- Prove2me | solution 1 for Auto.aux_caseTwo.scratch_cumulativeIic_hasDerivAt_outer
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T13:41:14.884257+00:00
-- url     : https://prove2.me/submissions/fe7b848a-44e3-46d3-ae5e-eca0f4a7f7e6

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
noncomputable section
open Filter Topology Metric
open Auto.aux_caseTwo
namespace Auto.aux_caseTwo
theorem _root_.solution {rho : ℝ → ℝ}
    (hcont : Continuous rho) (hint : Integrable rho) (x : ℝ) :
    HasDerivAt (fun y : ℝ => ∫ q in Set.Iic y, rho q) (rho x) x := by
  let R : ℝ → ℝ := fun y => ∫ q in Set.Iic y, rho q
  have hR_eq (y : ℝ) : R y = R 0 + ∫ q in 0..y, rho q := by
    have hdiff := intervalIntegral.integral_Iic_sub_Iic (μ := volume)
      (a := 0) (b := y) hint.integrableOn hint.integrableOn
    dsimp [R]
    linarith
  have hinterval : HasDerivAt (fun y : ℝ => ∫ q in 0..y, rho q) (rho x) x :=
    intervalIntegral.integral_hasDerivAt_right
      (hcont.intervalIntegrable 0 x)
      (hcont.stronglyMeasurableAtFilter volume (nhds x)) hcont.continuousAt
  have hsum : HasDerivAt (fun y : ℝ => R 0 + ∫ q in 0..y, rho q) (rho x) x := by
    exact hinterval.const_add (R 0)
  have hfun : (fun y : ℝ => ∫ q in Set.Iic y, rho q) =
      (fun y : ℝ => R 0 + ∫ q in 0..y, rho q) := by
    funext y
    exact hR_eq y
  rw [hfun]
  exact hsum
end Auto.aux_caseTwo
