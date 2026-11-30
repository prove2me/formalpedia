-- Prove2me | solution 1 for Auto.aux_lMultiplierAtScale_largeScaleIntegrand_memW0
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:45:31.844621+00:00
-- url     : https://prove2.me/submissions/eb688863-c985-450f-a367-a132df57e800

module
public import Definitions.hex_d9.hex_b0.Def_LeanNct_Auto_MainArgument_SandwichKernel
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Theorems.hex_f4.hex_85.Thm_Auto_aux_standardBumpRescale_memW0
public import Theorems.hex_fc.hex_9e.Thm_Auto_MemW0_aux_mul_prod
public import Theorems.hex_85.hex_74.Thm_Auto_aux_memW0_comp_continuousLinearEquiv
public import Theorems.hex_93.hex_6d.Thm_Auto_aux_memW0_sub


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Topology Metric
open scoped BigOperators ENNReal Real FourierTransform RealInnerProductSpace Convolution
noncomputable section
namespace Auto
theorem _root_.solution
    {F : RealPlane → ℝ} (hF : MemW0 F) (t : ℝ) (ht : 0 < t) :
    MemW0 (fun z : RealPlane × ℝ =>
      F (z.1.1, z.2) *
        (standardBumpRescale t (z.1.2 - z.2) - standardBumpRescale t z.1.2)) := by
  let : Measure.IsAddHaarMeasure (volume : Measure (RealPlane × ℝ)) :=
    Measure.prod.instIsAddHaarMeasure _ _
  let P : RealPlane × ℝ → ℝ := fun z => F z.1 * standardBumpRescale t z.2
  have hP : MemW0 P := by
    simpa [P] using hF.aux_mul_prod (aux_standardBumpRescale_memW0 ht)
  have hshift : MemW0 (P ∘ aux_lMultiplierAtScale_largeScaleShear) :=
    Auto.aux_memW0_comp_continuousLinearEquiv hP
      aux_lMultiplierAtScale_largeScaleShear
  have hplain : MemW0 (P ∘ aux_lMultiplierAtScale_largeScaleReorder) :=
    Auto.aux_memW0_comp_continuousLinearEquiv hP
      aux_lMultiplierAtScale_largeScaleReorder
  have hsub := Auto.aux_memW0_sub hshift hplain
  convert hsub using 1
  funext z
  rcases z with ⟨⟨x, y⟩, q⟩
  dsimp [P, Function.comp_def, aux_lMultiplierAtScale_largeScaleShear,
    aux_lMultiplierAtScale_largeScaleReorder]
  ring
end Auto
