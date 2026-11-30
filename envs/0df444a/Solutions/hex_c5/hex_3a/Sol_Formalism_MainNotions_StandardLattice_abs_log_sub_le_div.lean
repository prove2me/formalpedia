-- Prove2me | solution 1 for Formalism.MainNotions.StandardLattice.abs_log_sub_le_div
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T21:55:28.415243+00:00
-- url     : https://prove2.me/submissions/42826009-076b-4fd1-b724-2068abd4f441

import Definitions.hex_c9.hex_b5.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_LemmaFiveOneOfTheoremTwo
import Definitions.hex_11.hex_63.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_LogVandermondeVariationGeneric
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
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
open Formalism Formalism.MainNotions Formalism.MainNotions.StandardLattice
open NumberField Formalism.BasicNotions Finset
namespace Formalism.MainNotions.StandardLattice
theorem _root_.solution (X X' e c : ℝ) (hc : 0 < c) (hX : c ≤ X) (hX' : c ≤ X') (he : |X - X'| ≤ e) :
    |Real.log X - Real.log X'| ≤ e / c := by
  have he0 : 0 ≤ e := le_trans (abs_nonneg _) he
  have key : ∀ A B : ℝ, c ≤ A → c ≤ B → A - B ≤ e → Real.log A - Real.log B ≤ e / c := by
    intro A B hA hB hAB
    have hA0 : 0 < A := lt_of_lt_of_le hc hA
    have hB0 : 0 < B := lt_of_lt_of_le hc hB
    rw [← Real.log_div hA0.ne' hB0.ne']
    have h1 := Real.log_le_sub_one_of_pos (div_pos hA0 hB0)
    rw [div_sub_one hB0.ne'] at h1
    rcases le_total (A - B) 0 with hn | hn
    · have h2 : (A - B) / B ≤ 0 := div_nonpos_of_nonpos_of_nonneg hn hB0.le
      have h3 : 0 ≤ e / c := div_nonneg he0 hc.le
      linarith
    · have h2 : (A - B) / B ≤ (A - B) / c := div_le_div_of_nonneg_left hn hc hB
      have h3 : (A - B) / c ≤ e / c := div_le_div_of_nonneg_right hAB hc.le
      linarith
  have h := abs_le.mp he
  rw [abs_le]
  constructor
  · have := key X' X hX' hX (by linarith [h.1])
    linarith
  · exact key X X' hX hX' (by linarith [h.2])
end Formalism.MainNotions.StandardLattice
