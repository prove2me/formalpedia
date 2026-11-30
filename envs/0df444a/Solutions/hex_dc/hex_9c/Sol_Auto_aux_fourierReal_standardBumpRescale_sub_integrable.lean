-- Prove2me | solution 1 for Auto.aux_fourierReal_standardBumpRescale_sub_integrable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:04:05.381272+00:00
-- url     : https://prove2.me/submissions/267f9552-9abe-43e9-a634-a369d28187a6

module
public import Definitions.hex_d9.hex_b0.Def_LeanNct_Auto_MainArgument_SandwichKernel
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Theorems.hex_5b.hex_31.Thm_Auto_aux_fourierReal_standardBumpRescale_sub
public import Theorems.hex_81.hex_55.Thm_Auto_aux_standardBumpFourier_integrable

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Topology Metric
open scoped BigOperators ENNReal Real FourierTransform RealInnerProductSpace Convolution
noncomputable section
namespace Auto
theorem _root_.solution
    (s t : ℝ) (hs : 0 < s) (ht : 0 < t) :
    Integrable (fun u => aux_fourierReal
      (fun x => standardBumpRescale s x - standardBumpRescale t x) u) := by
  let phiHat : ℝ → ℂ := FourierTransform.fourier (fun x : ℝ => (standardBump x : ℂ))
  have hphi : Integrable phiHat := by
    exact aux_standardBumpFourier_integrable
  have hsint : Integrable (fun u => phiHat (s * u)) :=
    hphi.comp_mul_left' (ne_of_gt hs)
  have htint : Integrable (fun u => phiHat (t * u)) :=
    hphi.comp_mul_left' (ne_of_gt ht)
  apply (hsint.sub htint).congr
  filter_upwards [] with u
  simpa [phiHat] using
    (aux_fourierReal_standardBumpRescale_sub s t u hs ht).symm
end Auto
