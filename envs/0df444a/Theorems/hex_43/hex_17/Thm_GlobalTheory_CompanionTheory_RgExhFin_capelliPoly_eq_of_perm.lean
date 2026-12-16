-- Prove2me | Theorems.hex_43.hex_17.Thm_GlobalTheory_CompanionTheory_RgExhFin_capelliPoly_eq_of_perm
-- name    : GlobalTheory.CompanionTheory.RgExhFin.capelliPoly_eq_of_perm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T05:08:19.17008+00:00
-- url     : https://prove2.me/theorems/43179bd7-2305-5749-92cd-753f51745c14
-- title:
--   Rg Exh Fin: capelli Poly eq of perm
-- statement:
--   The Rg Exh Fin construction uses the capelli Poly eq of perm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/HasCharOfScalChar.lean#L26-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/HasCharOfScalChar.lean#L26-L31

import Mathlib
import Definitions.hex_9a.hex_b6.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_SimpleDistinctness_ScalarCharacterOfL2Embedding
import Definitions.hex_26.hex_ea.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_Development
import Definitions.hex_dc.hex_cc.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_HasCharOfScalChar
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgExhFin
open CompanionTheory.RgExh CompanionTheory.RgExh.Fin
open Formalism.REAL (GlRel IsUnitary KHighest IsWeight)
open CompanionTheory.D.LK (IsKMod LocFin IsMin)
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.RgExhFin.capelliPoly_eq_of_perm {χ χ₂ : Fin n → ℂ} (τ τ₂ : Equiv.Perm (Fin n)) (h : ∀ a, χ (τ a) = χ₂ (τ₂ a)) :
    Formalism.QuantumDeterminants.capP χ = Formalism.QuantumDeterminants.capP χ₂ := by sorry
