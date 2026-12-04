-- Prove2me | solution 2 for UpperTheory.N.Num.cyclotomicWeightExponent_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T09:38:14.593978+00:00
-- url     : https://prove2.me/submissions/a7d3a23d-66df-4c2d-9354-32b33e160927

import Definitions.hex_9f.hex_9d.Def_Development_AutomorphicArithmetic_ResidueCharacters_InvariantsKilledOverCyclotomicAlt
import Definitions.hex_d5.hex_cf.Def_Development_AutomorphicArithmetic_ResidueCharacters_NumBounds
import Definitions.hex_46.hex_f0.Def_Development_AutomorphicArithmetic_ResidueCharacters_CyclotomicWeightExponentLe
import Theorems.hex_6a.hex_38.Thm_UpperTheory_N_Num_one_le_sN
import Theorems.hex_e7.hex_ab.Thm_UpperTheory_N_Num_lamN_le
import Theorems.hex_5a.hex_d8.Thm_UpperTheory_N_Num_one_le_lam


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
theorem _root_.solution (hl : 2 ≤ l) (hy : 1 ≤ y) (hh : (h : ℝ) ≤ 4 * y) (hN : (N : ℝ) ≤ 8 * y) {n : ℕ} {a : ℝ}
    (ha : 1 ≤ a) (hn : (n : ℝ) ≤ 8 * a) : (c0L l N h n : ℝ) ≤ 1000 * a * lam l (sN l N) y := by
  have hs := one_le_sN l N
  have h2 := lamN_le hl hy hh hN
  have hl1 := one_le_lam (s := sN l N) hl hy
  unfold c0L
  push_cast
  have hn1 : (n : ℝ) + 1 ≤ 9 * a := by linarith
  have hL0 : (0 : ℝ) ≤ lamN l N h := by positivity
  calc 20 * ((n : ℝ) + 1) * (lamN l N h : ℝ)
      ≤ 20 * (9 * a) * (3 * lam l (sN l N) y) := by
        apply mul_le_mul (by linarith) h2 hL0 (by linarith)
    _ ≤ 1000 * a * lam l (sN l N) y := by nlinarith
end UpperTheory.N.Num
