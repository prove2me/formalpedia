-- Prove2me | solution 1 for P2M_FubiniStudyChowHeightFormula__Adr_Sup_exists_fil_eq_bot_627423ffdcd1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T08:19:23.678265+00:00
-- url     : https://prove2.me/submissions/3c824056-381c-412e-8f02-f2a2344b3c5a

import Mathlib
import Definitions.hex_f0.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RatBasisLinearIndependentInt
import Definitions.hex_27.hex_48.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_DividedPowerAlgebras_ExistsFilEqBot
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open DividedPowers GlobalTheory.Cris GlobalTheory.PDA
open FubiniStudyChowHeightFormula₂ FubiniStudyChowHeightFormula₂.Adr
variable {R B C : Type} [CommRing R] [CommRing B] [CommRing C] {I : Ideal R} {J J' : Ideal B} {L : Ideal C}
namespace FubiniStudyChowHeightFormula₂.Adr
namespace Sup
theorem _root_.solution {δ : DividedPowers J} (h : IsNilDP δ) : ∃ N, ∀ n, N ≤ n → fil δ n = ⊥ := by
  obtain ⟨N, h⟩ := h
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [fil, Ideal.span_eq_bot]
  rintro _ ⟨l, h1, h2, rfl⟩
  exact h l h1 (hn.trans h2)
end Sup
end FubiniStudyChowHeightFormula₂.Adr
