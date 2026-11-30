-- Prove2me | Theorems.hex_47.hex_e8.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_segre_weight_mapDomain_5feae34b3500
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_segre_weight_mapDomain_5feae34b3500
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:34:14.907537+00:00
-- url     : https://prove2.me/theorems/47e8a880-1e1c-5a32-a60d-e26ccb653b4c
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization segre weight map Domain 5feae34b3500: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization segre weight map Dom
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization segre weight map Domain 5feae34b3500 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization segre weight map Domain 5feae34b3500 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/SegreInclWeightedHomogeneousComponent.lean#L18-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/SegreInclWeightedHomogeneousComponent.lean#L18-L29

import Mathlib
import Definitions.hex_f9.hex_42.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsSideLast
import Definitions.hex_e6.hex_76.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_SegreInclWeightedHomogeneousComponent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open MvPolynomial
open GroundTheory.Heights₂.Heights.NumbersDVR (MRing IsMultiProjPrime)
noncomputable section
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} {F : Type} [Field F]
omit [Fintype K]

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_segre_weight_mapDomain_5feae34b3500 (e : (Σ k, ι k) →₀ ℕ) :
    Finsupp.weight (NumbersDVR.blockWeight (segreIdx ι))
        (Finsupp.mapDomain (fun v : Σ k, ι k => (⟨Sum.inr v.1, v.2⟩ : Σ c, segreIdx ι c)) e) =
      Sum.elim (fun _ => 0) (Finsupp.weight (NumbersDVR.blockWeight ι) e) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«segre_weight_mapDomain» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_segre_weight_mapDomain_5feae34b3500
