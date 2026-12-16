-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RgExhFin.hasChar_of_scalChar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T05:14:03.551257+00:00
-- url     : https://prove2.me/submissions/2f4c30ac-5e51-49ae-95f5-f4c1170f1689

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
namespace GlobalTheory.CompanionTheory.RgExhFin
theorem _root_.solution {X : GMod n} {χ : Fin n → ℂ} (h : ScalChar X χ) : HasChar X χ :=
  ⟨1, fun Y => by rw [pow_one, h Y, sub_self]⟩
end GlobalTheory.CompanionTheory.RgExhFin
