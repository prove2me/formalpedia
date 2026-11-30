-- Prove2me | Theorems.hex_0c.hex_31.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_BergmanCompleteProof_aem_dens_6d6a548560af
-- name    : P2M_GroundTheory_Heights__Heights_EffectiveHS_BergmanCompleteProof_aem_dens_6d6a548560af
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T21:29:40.365809+00:00
-- url     : https://prove2.me/theorems/0c318e02-5c39-5256-a332-dee3c9ee11fe
-- title:
--   P2 M Ground Theory Heights  Heights Effective HS Bergman Complete Proof aem dens 6d6a548560af: P2 M Ground Theory Heights  Heights Effective HS Bergman Complete Proof aem dens 6d6a548560af
-- statement:
--   The P2 M Ground Theory Heights  Heights Effective HS Bergman Complete Proof aem dens 6d6a548560af construction uses the P2 M Ground Theory Heights  Heights Effective HS Bergman Complete Proof aem dens 6d6a548560af property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/EffectiveHilbertSamuel/PBergmanComplete.lean#L53-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/EffectiveHilbertSamuel/PBergmanComplete.lean#L53-L61

import Mathlib
import Definitions.hex_a0.hex_90.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_StatementsBergmanComplete
import Definitions.hex_cc.hex_b2.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_StatementsTopDensityChart
import Definitions.hex_30.hex_f1.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_StatementsLocUnifAnalytic
import Definitions.hex_54.hex_a4.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_PExtension
import Definitions.hex_d0.hex_e4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PPolydiscSubmean
import Definitions.hex_8c.hex_54.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_PBergmanComplete
import Theorems.hex_bf.hex_92.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_ExtensionProof_aem_dens_b8c02a1a1004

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
open MeasureTheory Set Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
  GroundTheory.Heights₂.Heights.HilbertSamuel
open scoped ENNReal
noncomputable section
open GroundTheory.Heights₂.Heights.EffectiveHS.BergmanCompleteProof
variable {D : ℕ} {U : Type} [TopologicalSpace U]

theorem P2M_GroundTheory_Heights__Heights_EffectiveHS_BergmanCompleteProof_aem_dens_6d6a548560af (A : FinHolAtlas D U) (ψ : Fin A.n → U → ℝ)
    (hψc : ∀ k, ContinuousOn (ψ k ∘ (A.chart k).symm) (A.chart k).target) (k : Fin A.n)
    {u : U → ℂ} (hu : A.HoloOn (A.chart k).source u) :
    AEMeasurable (fun y => ENNReal.ofReal (2 ^ D * ‖u ((A.chart k).symm y)‖ ^ 2 *
      Real.exp (-ψ k ((A.chart k).symm y)))) (volume.restrict (piece A k)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«EffectiveHS».«BergmanCompleteProof».«aem_dens» := P2M_GroundTheory_Heights__Heights_EffectiveHS_BergmanCompleteProof_aem_dens_6d6a548560af
