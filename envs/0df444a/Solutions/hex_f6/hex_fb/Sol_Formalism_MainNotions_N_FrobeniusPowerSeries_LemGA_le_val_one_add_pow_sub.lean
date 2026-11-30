-- Prove2me | solution 1 for Formalism.MainNotions.N.FrobeniusPowerSeries.LemGA.le_val_one_add_pow_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T10:34:53.212334+00:00
-- url     : https://prove2.me/submissions/9ce92451-2803-4e95-bf9e-14fa7d2e4b2d

import Mathlib
import Definitions.hex_a6.hex_36.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_LeValOneAddPowSub
import Theorems.hex_52.hex_ff.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_LemGA_natCast_nonneg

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
theorem _root_.solution (π : LL) (hπ0 : 0 ≤ v (1 + π)) {a : WithTop ℚ} (hπ : v π = a) (k : ℕ) :
    a + a ≤ v ((1 + π) ^ k - 1 - (k : LL) * π) := by
  induction k with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul, sub_self, sub_zero, AddValuation.map_zero]
    exact le_top
  | succ k ih =>
    have e : (1 + π) ^ (k + 1) - 1 - ((k + 1 : ℕ) : LL) * π
        = (1 + π) * ((1 + π) ^ k - 1 - (k : LL) * π) + (k : LL) * (π * π) := by
      push_cast; ring
    rw [e]
    apply AddValuation.map_le_add
    · rw [AddValuation.map_mul]; exact le_trans ih (le_add_of_nonneg_left hπ0)
    · rw [AddValuation.map_mul, AddValuation.map_mul, hπ]
      exact le_add_of_nonneg_left (natCast_nonneg v k)
end Formalism.MainNotions.N.FrobeniusPowerSeries.LemGA
