-- Prove2me | solution 1 for GlobalTheory.TopWindow.count_block
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T05:33:39.973035+00:00
-- url     : https://prove2.me/submissions/dbb8e410-3457-48ec-8c2f-919df48f3693

import Mathlib
import Definitions.hex_2c.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_JSmul
import Definitions.hex_3f.hex_34.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsTopData

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.TopWindow
open GlobalTheory.AdmLoc
namespace GlobalTheory.TopWindow
theorem _root_.solution (w : ℤ) (t : ℕ) (a : ℤ) :
    (block w t).count a = if w ≤ a ∧ a < w + t then 1 else 0 := by
  split_ifs with ha
  · exact Multiset.count_eq_one_of_mem (Finset.Ico _ _).nodup (mem_block.2 ha)
  · exact Multiset.count_eq_zero.2 fun hm => ha (mem_block.1 hm)
end GlobalTheory.TopWindow
