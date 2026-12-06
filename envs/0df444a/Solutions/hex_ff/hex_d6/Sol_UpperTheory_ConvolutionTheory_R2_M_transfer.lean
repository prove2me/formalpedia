-- Prove2me | solution 1 for UpperTheory.ConvolutionTheory.R2.M.transfer
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-05T22:24:36.663417+00:00
-- url     : https://prove2.me/submissions/f2535326-9f11-4ab5-9bf3-5e286b69ff36

import Definitions.hex_48.hex_3e.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_Smooth
import Definitions.hex_f7.hex_f1.Def_GroundTheory_AutomorphicForms_ReductionCore
import Definitions.hex_47.hex_be.Def_GroundTheory_AutomorphicForms_ReductionMeasure
import Definitions.hex_de.hex_cc.Def_GroundTheory_AutomorphicForms_HaarSK
import Definitions.hex_6e.hex_03.Def_GroundTheory_HeightsAndTheta_Theta_FundDomain
import Definitions.hex_3c.hex_f9.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_ReductionDomains_ContinuousEntry
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter
open GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.GJMatrix
open scoped Classical ENNReal NNReal Pointwise
open UpperTheory UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.R2
variable {F : Type} [Field F] [NumberField F]
open UpperTheory.ConvolutionTheory.R2.M
namespace UpperTheory.ConvolutionTheory.R2.M
theorem _root_.solution {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {m : Measure X} {n : Measure Y} {u : X → ℂ} {v : Y → ℂ}
    (hu : Measurable u) (hv : Measurable v)
    (h : ∀ φ : ℂ → ℝ≥0∞, Measurable φ → ∫⁻ x, φ (u x) ∂m = ∫⁻ y, φ (v y) ∂n) :
    (Integrable u m ↔ Integrable v n) ∧ ∫ x, u x ∂m = ∫ y, v y ∂n := by
  have e : m.map u = n.map v := by
    ext s hs
    rw [← lintegral_indicator_one hs, ← lintegral_indicator_one hs, lintegral_map (measurable_one.indicator hs) hu,
      lintegral_map (measurable_one.indicator hs) hv]
    exact h _ (measurable_one.indicator hs)
  constructor
  · have h1 := integrable_map_measure (μ := m) (f := u) (g := id) aestronglyMeasurable_id hu.aemeasurable
    have h2 := integrable_map_measure (μ := n) (f := v) (g := id) aestronglyMeasurable_id hv.aemeasurable
    rw [e] at h1
    exact h1.symm.trans h2
  · have h1 := integral_map (μ := m) (φ := u) (f := id) hu.aemeasurable aestronglyMeasurable_id
    have h2 := integral_map (μ := n) (φ := v) (f := id) hv.aemeasurable aestronglyMeasurable_id
    rw [e] at h1
    exact h1.symm.trans h2
end UpperTheory.ConvolutionTheory.R2.M
