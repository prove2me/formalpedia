-- Prove2me | solution 1 for ABC.consecutive_prime_powers_fixed_base
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @loader3229
-- created : 2026-12-13T08:30:12.134748+00:00
-- url     : https://prove2.me/submissions/14a9f38a-7018-43fb-bede-7dc77981a6e9
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Theorems.hex_e4.hex_ef.Thm_FCP_Diophantine_catalan_conjecture

namespace ABCCppFixed

theorem fixed_base (b : ℕ) (hb : 1 < b) :
    {a : ℕ | 1 < a ∧ ∃ m n : ℕ, 2 ≤ m ∧ 2 ≤ n ∧ a ^ m + 1 = b ^ n}.Finite := by
  refine Set.Finite.subset (Set.finite_singleton 2) ?_
  rintro a ⟨ha, m, n, hm, hn, heq⟩
  have heqZ : (b : ℤ) ^ n - (a : ℤ) ^ m = 1 := by
    have hpos : (b ^ n : ℕ) = a ^ m + 1 := heq.symm
    have h1 : ((b ^ n : ℕ) : ℤ) - ((a ^ m : ℕ) : ℤ) = 1 := by
      rw [hpos]
      push_cast
      ring
    simpa using h1
  have hcat := FCP.Diophantine.catalan_conjecture n m b a
    (by omega) (by omega) (by omega) (by omega) heqZ
  have ha2 : a = 2 := hcat.2.2.2
  simp [ha2]

end ABCCppFixed

open ABCCppFixed

theorem solution (b : ℕ) (hb : 1 < b) :
    {a : ℕ | 1 < a ∧ ∃ m n : ℕ, 2 ≤ m ∧ 2 ≤ n ∧ a ^ m + 1 = b ^ n}.Finite :=
  fixed_base b hb
