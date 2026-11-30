-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_EffectiveHS_LocUnifAnalytic_proof_174644b1b2d2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T21:35:13.975605+00:00
-- url     : https://prove2.me/submissions/f43ca5a3-48b2-4755-84fb-33aec14d622f

import Mathlib
import Definitions.hex_30.hex_f1.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_StatementsLocUnifAnalytic
import Definitions.hex_5d.hex_5c.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_PLocUnifAnalytic
import Theorems.hex_f4.hex_26.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_LocUnifAnalyticProof_analyticAt_of_sep_f20461e687ea

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.EffectiveHS
open Set Filter Topology Complex MeasureTheory Metric
open scoped Real
open GroundTheory.Heights₂.Heights.EffectiveHS.LocUnifAnalyticProof
namespace GroundTheory.Heights₂.Heights.EffectiveHS.LocUnifAnalyticProof
namespace _root_.GroundTheory.Heights₂.Heights.EffectiveHS.LocUnifAnalytic
theorem _root_.solution :
    LocUnifAnalytic.Statement := by
  intro D V f g hV hf hlim c hc
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hV c hc
  have hr : 0 < ε / 2 := half_pos hε
  have hsub : {w : Fin D → ℂ | ∀ j, ‖w j - c j‖ ≤ ε / 2} ⊆ V := by
    intro w hw
    apply hball
    rw [mem_ball]
    calc dist w c ≤ ε / 2 := (dist_pi_le_iff hr.le).2 fun j => by rw [dist_eq_norm]; exact hw j
      _ < ε := half_lt_self hε
  have hgc : ContinuousOn g V :=
    hlim.continuousOn (Frequently.of_forall fun n => (hf n).continuousOn)
  refine analyticAt_of_sep g c hr (hgc.mono hsub) fun w hw j => ?_
  have hwV := hsub hw
  let s : ℂ → (Fin D → ℂ) := fun t => Function.update w j t
  have hs : Continuous s := continuous_const.update j continuous_id
  have hS : IsOpen (s ⁻¹' V) := hV.preimage hs
  have hmem : w j ∈ s ⁻¹' V := by simpa [s] using hwV
  have hd : DifferentiableOn ℂ (g ∘ s) (s ⁻¹' V) := by
    refine (hlim.comp s (mapsTo_preimage s V) hs.continuousOn).differentiableOn ?_ hS
    refine Eventually.of_forall fun n t ht => ?_
    exact ((hf n (s t) ht).differentiableAt.comp t
      (hasFDerivAt_update (𝕜 := ℂ) w (i := j) t).differentiableAt).differentiableWithinAt
  exact hd.differentiableAt (hS.mem_nhds hmem)
end _root_.GroundTheory.Heights₂.Heights.EffectiveHS.LocUnifAnalytic
end GroundTheory.Heights₂.Heights.EffectiveHS.LocUnifAnalyticProof
