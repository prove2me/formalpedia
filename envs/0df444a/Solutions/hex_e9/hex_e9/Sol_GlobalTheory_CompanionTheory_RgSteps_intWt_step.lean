-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RgSteps.intWt_step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-30T16:43:37.146164+00:00
-- url     : https://prove2.me/submissions/7d70acb6-ba61-414b-976b-1da55a69f86b

import Definitions.hex_9a.hex_b6.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_SimpleDistinctness_ScalarCharacterOfL2Embedding
import Definitions.hex_43.hex_48.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_FiniteDimensionalComapSubtype
import Theorems.hex_7a.hex_8f.Thm_GlobalTheory_CompanionTheory_RgSteps_intWt_tens
import Theorems.hex_2c.hex_9b.Thm_GlobalTheory_CompanionTheory_RgSteps_intWt_sub

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgSteps
open CompanionTheory.RgExh
open Formalism.REAL (GlRel IsWeight)
open CompanionTheory.D.LK (LocFin)
open CompanionTheory.D.DSIC (KStab)
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.RgSteps
theorem _root_.solution (X : GMod n) (z : ℂ) (h : IntWt X) : IntWt (step X z) := by
  exact intWt_sub (CompanionTheory.RgExh.tens X) _ _ (intWt_tens X h)
end GlobalTheory.CompanionTheory.RgSteps
