-- Prove2me | solution 1 for GlobalTheory.FrobeniusDefect.nzd_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T12:03:37.35613+00:00
-- url     : https://prove2.me/submissions/2beda2b2-9966-41d0-b58c-17b482bcff58

import Mathlib
import Definitions.hex_c1.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobeniusEquationOfTwistedCocycleDefect
import Theorems.hex_c5.hex_95.Thm_GlobalTheory_FrobeniusDefect_nzd_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.FrobeniusDefect
open Matrix
variable {R : Type} [CommRing R] {d : ℕ}
namespace GlobalTheory.FrobeniusDefect
theorem _root_.solution {a : R} (ha : ∀ x : R, a * x = 0 → x = 0) :
    ∀ n : ℕ, ∀ x : R, a ^ n * x = 0 → x = 0
  | 0 => fun x h => by simpa using h
  | n + 1 => by rw [pow_succ]; exact nzd_mul (solution ha n) ha
end GlobalTheory.FrobeniusDefect
