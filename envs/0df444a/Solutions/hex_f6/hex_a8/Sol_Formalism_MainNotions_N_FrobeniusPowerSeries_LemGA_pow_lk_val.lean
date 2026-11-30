-- Prove2me | solution 1 for Formalism.MainNotions.N.FrobeniusPowerSeries.LemGA.pow_lk_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T17:23:08.193654+00:00
-- url     : https://prove2.me/submissions/2e760d88-49c2-4001-a410-2814896f2b40

import Mathlib
import Definitions.hex_a6.hex_36.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_LeValOneAddPowSub
import Theorems.hex_e8.hex_7d.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_LemGA_pow_l_val

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.FrobeniusPowerSeries
open Formalism.MainNotions.N.FrobeniusPowerSeries.LemGA
variable {LL : Type*} [Field LL] (v : AddValuation LL (WithTop ℚ))
namespace Formalism.MainNotions.N.FrobeniusPowerSeries.LemGA
theorem _root_.solution (l : ℕ) (hl : l.Prime) (hl2 : l ≠ 2) (hvl : v (l : LL) = 1) {y : LL}
    {a : WithTop ℚ} (ha : 1 ≤ a) (h : v (y - 1) = a) (k : ℕ) :
    v (y ^ (l ^ k) - 1) = a + k := by
  induction k with
  | zero => rw [pow_zero, pow_one, h, Nat.cast_zero, add_zero]
  | succ k ih =>
    have hk0 : (0 : WithTop ℚ) ≤ k := by exact_mod_cast (Nat.cast_nonneg k : (0 : ℚ) ≤ k)
    rw [pow_succ, pow_mul, pow_l_val v l hl hl2 hvl (le_trans ha (le_add_of_nonneg_right hk0)) ih,
      Nat.cast_succ, add_assoc]
end Formalism.MainNotions.N.FrobeniusPowerSeries.LemGA
