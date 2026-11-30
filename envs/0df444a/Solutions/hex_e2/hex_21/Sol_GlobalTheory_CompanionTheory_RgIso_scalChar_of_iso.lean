-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RgIso.scalChar_of_iso
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-30T16:53:11.1384+00:00
-- url     : https://prove2.me/submissions/929cde51-0f0d-4608-b6f7-fc7800b908ab

import Definitions.hex_9a.hex_b6.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_SimpleDistinctness_ScalarCharacterOfL2Embedding
import Definitions.hex_2d.hex_9d.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_IsWeightOfIntertwine
import Theorems.hex_df.hex_ad.Thm_GlobalTheory_CompanionTheory_RgIso_cj_smul_one
import Theorems.hex_28.hex_11.Thm_GlobalTheory_CompanionTheory_RgIso_cj_qdet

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
namespace GlobalTheory.CompanionTheory.RgIso
theorem _root_.solution {X Y : GMod n} (h : Iso X Y) (χ : Fin n → ℂ) (hX : ScalChar X χ) : ScalChar Y χ := by
  obtain ⟨e, he⟩ := h
  intro t
  rw [← cj_qdet e he, hX t, cj_smul_one]
end GlobalTheory.CompanionTheory.RgIso
