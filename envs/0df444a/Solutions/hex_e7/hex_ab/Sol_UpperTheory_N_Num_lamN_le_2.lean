-- Prove2me | solution 2 for UpperTheory.N.Num.lamN_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T21:48:49.236694+00:00
-- url     : https://prove2.me/submissions/e3404262-22ca-4032-b013-f93311afd374

import Definitions.hex_9f.hex_9d.Def_Development_AutomorphicArithmetic_ResidueCharacters_InvariantsKilledOverCyclotomicAlt
import Definitions.hex_d5.hex_cf.Def_Development_AutomorphicArithmetic_ResidueCharacters_NumBounds
import Definitions.hex_46.hex_f0.Def_Development_AutomorphicArithmetic_ResidueCharacters_CyclotomicWeightExponentLe
import Theorems.hex_6a.hex_38.Thm_UpperTheory_N_Num_one_le_sN
import Theorems.hex_6e.hex_85.Thm_UpperTheory_N_Num_natLog_le_lam
import Theorems.hex_67.hex_19.Thm_UpperTheory_N_Num_s_le_lam


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory UpperTheory.N UpperTheory.N.Num
variable {l N h : ℕ} {y : ℝ}
namespace UpperTheory.N.Num
theorem _root_.solution (hl : 2 ≤ l) (hy : 1 ≤ y) (hh : (h : ℝ) ≤ 4 * y) (hN : (N : ℝ) ≤ 8 * y) :
    (lamN l N h : ℝ) ≤ 3 * lam l (sN l N) y := by
  have h1 := natLog_le_lam hl (one_le_sN l N) hy (n := 2 * h) (by push_cast; linarith)
  have h2 := natLog_le_lam hl (one_le_sN l N) hy hN
  have h3 := s_le_lam (s := sN l N) hl hy
  unfold lamN
  push_cast
  linarith
end UpperTheory.N.Num
