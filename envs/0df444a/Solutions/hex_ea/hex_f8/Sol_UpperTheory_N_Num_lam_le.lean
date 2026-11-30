-- Prove2me | solution 1 for UpperTheory.N.Num.lam_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T02:35:04.713493+00:00
-- url     : https://prove2.me/submissions/7f014a67-71c9-48eb-a0ee-bd50cf8a5a71

import Mathlib
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_d5.hex_cf.Def_Development_AutomorphicArithmetic_ResidueCharacters_NumBounds

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions
open UpperTheory UpperTheory.N UpperTheory.N.Num
variable {l s : ℕ} {h : ℝ}
namespace UpperTheory.N.Num
theorem _root_.solution (hl : 2 ≤ l) (hs : 1 ≤ s) (hh : 1 ≤ h) : lam l s h ≤ 6 * h * s := by
  have hl2 : (2 : ℝ) ≤ l := by exact_mod_cast hl
  have hs' : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hlog2 := Real.log_two_gt_d9
  have hlogl : Real.log 2 ≤ Real.log l := Real.log_le_log (by norm_num) hl2
  have hx : 0 < 2 * h := by linarith
  have hlx : Real.log (2 * h) ≤ 2 * h - 1 := Real.log_le_sub_one_of_pos hx
  have hlx0 : 0 ≤ Real.log (2 * h) := Real.log_nonneg (by linarith)
  have hb : Real.logb l (2 * h) ≤ 3 * h := by
    unfold Real.logb
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  unfold lam
  nlinarith
end UpperTheory.N.Num
