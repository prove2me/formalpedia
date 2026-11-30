-- Prove2me | Theorems.hex_35.hex_c6.Thm_GlobalTheory_CompanionTheory_RgIso_kHighest_of_intertwine
-- name    : GlobalTheory.CompanionTheory.RgIso.kHighest_of_intertwine
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-30T16:31:09.265134+00:00
-- url     : https://prove2.me/theorems/35c6cc86-edc1-5065-9cf1-0598d4ae8ad2
-- title:
--   Rg Iso: k Highest of intertwine
-- statement:
--   The Rg Iso construction uses the k Highest of intertwine property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/IsWeightOfIntertwine.lean#L126-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/IsWeightOfIntertwine.lean#L126-L130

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

theorem GlobalTheory.CompanionTheory.RgIso.kHighest_of_intertwine {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (e : V ≃ₗ[ℂ] W) (ε : Fin n → Bool) (E : Fin n → Fin n → Module.End ℂ V) (F : Fin n → Fin n → Module.End ℂ W)
    (he : ∀ a b x, e (E a b x) = F a b (e x)) {μ : Fin n → ℝ} {x : V} (h : KHighest ε E μ x) :
    KHighest ε F μ (e x) := by sorry
