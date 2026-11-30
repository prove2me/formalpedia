-- Prove2me | Theorems.hex_11.hex_2d.Thm_GlobalTheory_CompanionTheory_RgIso_iso_trans
-- name    : GlobalTheory.CompanionTheory.RgIso.iso_trans
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-30T16:31:20.290348+00:00
-- url     : https://prove2.me/theorems/112d59ec-13a3-5a30-9a28-cbeb94290f9f
-- title:
--   Rg Iso: iso trans
-- statement:
--   The Rg Iso construction uses the iso trans property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/IsWeightOfIntertwine.lean#L26-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/IsWeightOfIntertwine.lean#L26-L28

import Definitions.hex_9a.hex_b6.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_SimpleDistinctness_ScalarCharacterOfL2Embedding
import Definitions.hex_2d.hex_9d.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_IsWeightOfIntertwine
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgIso
open CompanionTheory.RgExh
open Formalism.REAL (GlRel qdet qminor Tm KHighest IsWeight)
open CompanionTheory.D.LK (LocFin IsMin)
open CompanionTheory.D.DSIC (KStab)
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.RgIso.iso_trans {X Y Z : GMod n} : Iso X Y → Iso Y Z → Iso X Z := by sorry
