-- Prove2me | solution 1 for P2M_FubiniStudyChowHeightFormula__Adr_Fil_exists_lev_cb824b128c2f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:38:56.769491+00:00
-- url     : https://prove2.me/submissions/f99e7b91-8f8b-4845-a881-a6360aaccb69

import Mathlib
import Definitions.hex_a8.hex_ac.Def_Development_WeilBound_LevelCriteria_IsLevOneIff
import Definitions.hex_e8.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DividedPowerFiltration
import Definitions.hex_ee.hex_ed.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_DividedPowerAlgebras_FilIsSubDPIdeal
import Theorems.hex_e7.hex_f2.Thm_GlobalTheory_Cris_ExpBij_dpFil_anti
import Theorems.hex_fb.hex_94.Thm_GlobalTheory_Cris_ExpBij_exists_dpFil_eq_bot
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
open FubiniStudyChowHeightFormula₂ FubiniStudyChowHeightFormula₂.Adr FubiniStudyChowHeightFormula₂.Adr.Fil
variable {B : Type} [CommRing B]
namespace FubiniStudyChowHeightFormula₂.Adr.Fil
theorem _root_.solution {J : Ideal B} {δ : DividedPowers J} (h : IsNilDP δ) : ∃ n, 1 ≤ n ∧ IsLev δ n := by
  obtain ⟨N, hN⟩ := ExpBij.exists_dpFil_eq_bot h
  exact ⟨N + 1, Nat.le_add_left _ _, le_bot_iff.1 ((ExpBij.dpFil_anti δ N.le_succ).trans hN.le)⟩
end FubiniStudyChowHeightFormula₂.Adr.Fil
