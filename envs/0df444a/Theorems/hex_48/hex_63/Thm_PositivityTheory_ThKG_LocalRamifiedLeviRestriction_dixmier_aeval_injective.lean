-- Prove2me | Theorems.hex_48.hex_63.Thm_PositivityTheory_ThKG_LocalRamifiedLeviRestriction_dixmier_aeval_injective
-- name    : PositivityTheory.ThKG.LocalRamifiedLeviRestriction.dixmier_aeval_injective
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T18:38:10.47224+00:00
-- url     : https://prove2.me/theorems/4863b083-a107-5683-ad4f-2a9fe6912495
-- title:
--   Local Ramified Levi Restriction: dixmier aeval injective
-- statement:
--   The Local Ramified Levi Restriction construction uses the dixmier aeval injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/DixmierCommutants/SlopeTestRemainingChoices.lean#L10-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/DixmierCommutants/SlopeTestRemainingChoices.lean#L10-L31

import Definitions.hex_e1.hex_11.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_FullOfSoLoc
import Definitions.hex_a2.hex_88.Def_Development_WeilBound_ThetaLifts_LocalTheory_DixmierCommutants_SlopeTestRemainingChoices
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKG PositivityTheory.ThKG.LocalRamifiedLeviRestriction
open Polynomial

theorem PositivityTheory.ThKG.LocalRamifiedLeviRestriction.dixmier_aeval_injective {V : Type} [AddCommGroup V] [Module ℂ V] (T : Module.End ℂ V)
    (hT : ∀ c : ℂ, Function.Injective ⇑(T - c • (1 : Module.End ℂ V))) (p : ℂ[X]) (hp : p ≠ 0) :
    Function.Injective (aeval T p) := by sorry
