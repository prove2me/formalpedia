-- Prove2me | solution 1 for GroundTheory.Automorphic.Sobolev.opBound_smulLeft_fourierMultiplier
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T13:44:42.7691+00:00
-- url     : https://prove2.me/submissions/8d19e980-ea59-4e66-b2f4-73f6aefa5ad2

import Mathlib
import Definitions.hex_7a.hex_e0.Def_GroundTheory_AutomorphicForms_PartialDifferential_EllipticLocal
import Definitions.hex_03.hex_11.Def_GroundTheory_AutomorphicForms_PartialDifferential_EllipticLocalRegularity
import Theorems.hex_e1.hex_14.Thm_GroundTheory_Automorphic_Sobolev_norm_ofSchwartz_smulLeft_fourierMultiplier_le
import Theorems.hex_7f.hex_7c.Thm_GroundTheory_Automorphic_Sobolev_smulLeftCLM_coe
import Theorems.hex_29.hex_de.Thm_GroundTheory_Automorphic_Sobolev_sob_le_of_schwartz
import Theorems.hex_6c.hex_1c.Thm_GroundTheory_Automorphic_Sobolev_sob_ofSchwartz


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.Sobolev
open TemperedDistribution MeasureTheory FourierTransform LineDeriv
open scoped SchwartzMap ENNReal ContDiff
noncomputable section
set_option linter.unusedSectionVars false
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
namespace GroundTheory.Automorphic.Sobolev
theorem _root_.solution (χ : 𝓢(E, ℂ)) {g : E → ℂ} (hg : g.HasTemperateGrowth)
    (t : ℝ) (hA : MemLp (weight t : E → ℂ) 2 volume)
    (hB : MemLp (fun ξ ↦ g ξ * weight (-t) ξ) 2 volume) :
    OpBound (smulLeftCLM ℂ (χ : E → ℂ) ∘L fourierMultiplierCLM ℂ g) t t
      ((∫ x, ‖χ x‖) * (eLpNorm (weight t : E → ℂ) 2 volume).toReal *
        (eLpNorm (fun ξ ↦ g ξ * weight (-t) ξ) 2 volume).toReal) := by
  intro u hu
  refine sob_le_of_schwartz _ (by positivity) (fun φ ↦ ?_) hu
  rw [ContinuousLinearMap.comp_apply, fourierMultiplierCLM_toTemperedDistributionCLM_eq hg,
    smulLeftCLM_coe, sob_ofSchwartz, sob_ofSchwartz, ← ofReal_norm, ← ofReal_norm,
    ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal
    (norm_ofSchwartz_smulLeft_fourierMultiplier_le χ hg t hA hB φ)
end GroundTheory.Automorphic.Sobolev
