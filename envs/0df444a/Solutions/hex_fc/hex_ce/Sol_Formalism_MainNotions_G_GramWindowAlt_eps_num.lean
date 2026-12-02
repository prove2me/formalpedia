-- Prove2me | solution 1 for Formalism.MainNotions.G.GramWindowAlt.eps_num
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T13:09:44.353155+00:00
-- url     : https://prove2.me/submissions/34aa9062-b89a-4f9e-a8c7-3f82ca008610

import Definitions.hex_9a.hex_20.Def_Formalism_SharpRestriction_GrowthBounds_FockGramWindow_RestWinOfLvl
import Definitions.hex_e2.hex_de.Def_Formalism_SharpRestriction_GrowthBounds_FockGramWindow_FirstCoefficientLeDiv
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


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
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.MainNotions.G.CountingStatementReduction Formalism.MainNotions.G.SymmetricFormBlocks
variable {C0 CE1 CE2 : ℝ} {X : flipOneThree.Inst}
namespace Formalism.MainNotions.G.GramWindowAlt
theorem _root_.solution (Y D1 κ q h x0l fl E : ℝ) (hY : 1 ≤ Y) (hκ : 0 < κ) (hD : κ ≤ D1) (hq0 : 0 ≤ q) (hq : q ≤ 1 / (2 * Y))
    (hh0 : 0 ≤ h) (hh : h ≤ κ) (hx : x0l ≤ κ) (hfl : fl ≤ D1) (hE : Y * D1 ≤ E) :
    q + (x0l + fl + q * h) / E ≤ 5 / Y := by
  have hD1 : 0 < D1 := lt_of_lt_of_le hκ hD
  have hY0 : 0 < Y := by linarith
  have hYD : 0 < Y * D1 := mul_pos hY0 hD1
  have hE0 : 0 < E := lt_of_lt_of_le hYD hE
  have hq1 : q ≤ 1 := by
    have : 1 / (2 * Y) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith
    linarith
  have hqh : q * h ≤ D1 := by nlinarith [mul_le_mul_of_nonneg_right hq1 hh0]
  have hnum : x0l + fl + q * h ≤ 3 * D1 := by linarith
  have h1 : (x0l + fl + q * h) / E ≤ 3 / Y := by
    rw [div_le_div_iff₀ hE0 hY0]
    nlinarith [mul_le_mul_of_nonneg_right hnum hY0.le]
  have h2 : q ≤ 1 / Y := by
    have : 1 / (2 * Y) ≤ 1 / Y := by
      gcongr
      linarith
    linarith
  have h3 : 1 / Y + 3 / Y ≤ 5 / Y := by
    rw [← add_div]
    gcongr
    norm_num
  linarith
end Formalism.MainNotions.G.GramWindowAlt
