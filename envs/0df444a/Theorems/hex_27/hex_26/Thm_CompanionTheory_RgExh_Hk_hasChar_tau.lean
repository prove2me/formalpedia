-- Prove2me | Theorems.hex_27.hex_26.Thm_CompanionTheory_RgExh_Hk_hasChar_tau
-- name    : CompanionTheory.RgExh.Hk.hasChar_tau
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T16:28:44.707849+00:00
-- url     : https://prove2.me/theorems/27260dc2-cf9e-5f84-bb57-eaaea8578fb4
-- title:
--   Hk: has Char tau
-- statement:
--   The Hk construction uses the has Char tau property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/RealGroups/DiscreteSeries/DiscreteSeriesClassification/DiscreteSeriesExhaustion/HeckeAlgebraActions/HeckeDuality/HasCharOfEquiv.lean#L32-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/RealGroups/DiscreteSeries/DiscreteSeriesClassification/DiscreteSeriesExhaustion/HeckeAlgebraActions/HeckeDuality/HasCharOfEquiv.lean#L32-L43

import Definitions.hex_97.hex_1d.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_HeckeAlgebraActions_HeckeDuality_GlRelTau
import Definitions.hex_80.hex_af.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_ImportsExtraMore
import Definitions.hex_91.hex_61.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_HeckeAlgebraActions_HeckeDuality_HasCharOfEquiv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open CompanionTheory CompanionTheory.RgExh CompanionTheory.RgExh.Hk
open Formalism.REAL (GlRel qdet)
variable {n : ℕ}

theorem CompanionTheory.RgExh.Hk.hasChar_tau (hT : QdetTau) {X : GMod n} {χ : Fin n → ℂ} (h : HasChar X χ) :
    HasChar (tauMod X) (-χ) := by sorry
