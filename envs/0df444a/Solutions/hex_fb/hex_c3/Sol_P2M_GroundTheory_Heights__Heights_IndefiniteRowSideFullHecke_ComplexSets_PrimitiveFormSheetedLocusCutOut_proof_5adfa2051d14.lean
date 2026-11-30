-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_ComplexSets_PrimitiveFormSheetedLocusCutOut_proof_5adfa2051d14
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T04:48:41.221421+00:00
-- url     : https://prove2.me/submissions/7b4442f8-1e18-4746-af45-e357d2d6012b

import Mathlib
import Definitions.hex_ed.hex_84.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StPrimitiveFormFullRootFactor
import Definitions.hex_62.hex_1b.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PPrimitiveFormSheetedLocusCutOut

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.ComplexSets
open Topology
namespace GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.ComplexSets
namespace PrimitiveFormSheetedLocusCutOut
theorem _root_.solution (hfac : PrimitiveFormFullRootFactor.Statement)
    (hiff : PrimitiveFormSheetedIffRootFull.Statement) : PrimitiveFormSheetedLocusCutOut.Statement := by
  intro σ _ X w d A hX hiso ℓ N a δ q ha hδ hq hδ0 hP hsep hQ
  obtain ⟨W, B, C, E, hW, hwW, hB, hwB, han, hCE, hroot⟩ :=
    hfac σ X w d A hX hiso ℓ N a δ q ha hδ hq hδ0 hP hsep hQ
  have hBn : ∀ᶠ z in 𝓝 w, A z ∈ B := A.continuous.continuousAt.preimage_mem_nhds (hB.mem_nhds hwB)
  have hc : ∀ F : (Fin d → ℂ) → ℂ → ℂ, AnalyticAt ℂ (fun u : (Fin d → ℂ) × ℂ => F u.1 u.2) (A w, ℓ w) →
      AnalyticAt ℂ (fun z => F (A z) (ℓ z)) w := fun F hF =>
    (show AnalyticAt ℂ (fun u : (Fin d → ℂ) × ℂ => F u.1 u.2) ((A.prod ℓ) w) from hF).comp
      ((A.prod ℓ).analyticAt w)
  refine ⟨fun z => C (A z) (ℓ z), fun z => E (A z) (ℓ z), hc C (han _ hwB _).1, hc E (han _ hwB _).2, ?_, ?_⟩
  · filter_upwards [hBn, hP] with z hz hPz hzX
    rw [hCE _ hz]
    exact hPz hzX
  · filter_upwards [hBn, hP, hiff σ X w d A ℓ N a δ q ha hδ hq hP hsep hQ, hW.mem_nhds hwW] with
      z hz hPz hsh hzW hzX hzδ
    have hr := hroot _ hz hzδ (ℓ z) (hPz hzX)
    have hs := hsh hzX hzδ W hW hzW
    exact ⟨hs.trans hr.1.symm, fun h h0 => hr.2.mp h0 (hs.mp h)⟩
end PrimitiveFormSheetedLocusCutOut
end GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.ComplexSets
