-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_NumbersDVR_SegreFlagCutChartSection_coneMap_component_10d22217f45e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T01:25:04.55943+00:00
-- url     : https://prove2.me/submissions/655a2795-9e06-4148-a755-fb77cf4ca7f2

import Mathlib
import Definitions.hex_90.hex_fd.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsSegreFlagCutChartSection
import Definitions.hex_0f.hex_0a.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PSegreFlagCutForms
import Definitions.hex_ab.hex_2f.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PSegreFlagCutChartSectionTools
import Theorems.hex_c2.hex_13.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_SegreFlagCutChartSection_coneMap_monomial_isWeightedHomogeneous_3b669900eb41
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NumbersDVR
open MvPolynomial GenericProjClosureDivisor
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.NumbersDVR.SegreFlagCutChartSection
variable {O : Type} [CommRing O] {Φ : Type} [Field Φ] [Algebra O Φ] {K : Type} [DecidableEq K] {ι : K → Type}
namespace GroundTheory.Heights₂.Heights.NumbersDVR.SegreFlagCutChartSection
theorem _root_.solution (z : (Σ k, ι k) → Φ) (b : K → ℕ) (f : MRing ι O) :
    weightedHomogeneousComponent (coneWeight K) b (pointConeMap O z f) =
      pointConeMap O z (weightedHomogeneousComponent (blockWeight ι) b f) := by
  induction f using MvPolynomial.induction_on' with
  | monomial d a =>
    have h1 := coneMap_monomial_isWeightedHomogeneous (K := K) (O := O) z d a
    have h2 : IsWeightedHomogeneous (blockWeight ι) (monomial d a : MRing ι O)
        (Finsupp.weight (blockWeight ι) d) := isWeightedHomogeneous_monomial _ _ _ rfl
    by_cases h : b = Finsupp.weight (blockWeight ι) d
    · subst h
      rw [h1.weightedHomogeneousComponent_same, h2.weightedHomogeneousComponent_same]
    · rw [h1.weightedHomogeneousComponent_ne _ h, h2.weightedHomogeneousComponent_ne _ h, map_zero]
  | add f g hf hg => simp only [map_add, hf, hg]
end GroundTheory.Heights₂.Heights.NumbersDVR.SegreFlagCutChartSection
