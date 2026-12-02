-- Prove2me | solution 1 for Formalism.MainNotions.G.GramWindowAlt.restWinE_proved
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T13:24:24.302823+00:00
-- url     : https://prove2.me/submissions/e925cee4-a6fa-4f6e-86e9-e9d9f499dd39

import Definitions.hex_e6.hex_d3.Def_Formalism_SharpRestriction_GrowthBounds_FockGramWindow_InitialPointNumericBound
import Definitions.hex_fa.hex_3c.Def_Formalism_SharpRestriction_GrowthBounds_FockGramWindow_WinLvl
import Definitions.hex_4b.hex_ed.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_LatMin
import Definitions.hex_7c.hex_0d.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_DiagRank
import Definitions.hex_10.hex_a1.Def_Formalism_SharpRestriction_GrowthBounds_FockGramWindow
import Theorems.hex_75.hex_9d.Thm_Formalism_MainNotions_G_GramWindowAlt_a_mem_win
import Theorems.hex_dd.hex_aa.Thm_Formalism_MainNotions_G_GramWindowAlt_restWinNum_proved
import Theorems.hex_54.hex_e0.Thm_Formalism_MainNotions_G_GramWindowAlt_restWin_of_lvl
import Theorems.hex_c4.hex_2a.Thm_Formalism_MainNotions_G_GramWindowAlt_winLvl
import Theorems.hex_d6.hex_17.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_segFacts


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.GramWindowAlt
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.MainNotions.G.CountingStatementReduction Formalism.MainNotions.G.SymmetricFormBlocks
namespace Formalism.MainNotions.G.GramWindowAlt
theorem _root_.solution (D : Formalism.BasicNotions.D7) : RestWinE D := by
  intro Cc _
  refine ⟨1, one_pos, fun C0 _ => ⟨1, one_pos, fun CE1 CE2 h1 h2 => ⟨2, two_pos, fun CYb Cde Ck CD Cb a1 _ _ a4 a5 => ?_⟩⟩⟩
  intro Ckap Cs CM hCM X _ hH
  have hS : SegFacts C0 CE1 CE2 X := segFacts a1 (by linarith) (by linarith) (by linarith) (by linarith) hH
  have hpk : X.L.k ^ 2 * X.L.Y ^ 2 ≤ (X.L.p : ℝ) := by
    obtain ⟨h0, -⟩ := hH
    obtain ⟨-, hpk, -⟩ := h0
    exact hpk
  exact restWin_of_lvl (by linarith) (by linarith) (by linarith) hH CM winLvl (restWinNum_proved hS hpk CM hCM)
    (a_mem_win hS)
end Formalism.MainNotions.G.GramWindowAlt
