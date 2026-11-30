-- Prove2me | solution 1 for UpperTheory.SmallSum.sum_log_le_of_dvd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T00:22:35.999821+00:00
-- url     : https://prove2.me/submissions/08e7e7ca-74e4-4fc0-8f43-0474aa3e360d

import Mathlib
import Definitions.hex_c0.hex_d0.Def_Development_AutomorphicArithmetic_CyclotomicBounds_SmallSum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory UpperTheory.SmallSum
open Finset
namespace UpperTheory.SmallSum
theorem _root_.solution {N : ℕ} (hN : N ≠ 0) (T : Finset ℕ) (hT : ∀ l ∈ T, l.Prime ∧ l ∣ N) :
    ∑ l ∈ T, Real.log l ≤ Real.log N := by
  have hdvd : (∏ l ∈ T, l) ∣ N :=
    Finset.prod_primes_dvd N (fun l hl => (hT l hl).1.prime) (fun l hl => (hT l hl).2)
  have hpos : 0 < ∏ l ∈ T, l :=
    Nat.pos_of_ne_zero (fun h => hN (Nat.eq_zero_of_zero_dvd (h ▸ hdvd)))
  rw [← Real.log_prod (fun l hl => by exact_mod_cast (hT l hl).1.ne_zero), ← Nat.cast_prod]
  exact Real.log_le_log (by exact_mod_cast hpos)
    (by exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hN) hdvd)
end UpperTheory.SmallSum
