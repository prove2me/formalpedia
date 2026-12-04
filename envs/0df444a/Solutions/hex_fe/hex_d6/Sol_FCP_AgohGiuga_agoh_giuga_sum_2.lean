-- Prove2me | solution 2 for FCP.AgohGiuga.agoh_giuga_sum
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @rainrat
-- created : 2026-12-04T18:40:17.944031+00:00
-- url     : https://prove2.me/submissions/7f59d6ce-0aa4-4c56-82bf-94f29c7e8085
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_f4.hex_7c.Thm_FCP_AgohGiuga_giuga_criterion
import Theorems.hex_cf.hex_d8.Thm_FCP_AgohGiuga_giuga_conjecture_arith

open Finset
open FCP.AgohGiuga

/-- Forward direction of Giuga's congruence, adapted from the locally verified proof in
    /home/chris/lefttosolve/open-math-agents/.oma/agoh-done.md. -/
private theorem prime_dvd_sum (p : ℕ) (hp : p.Prime) :
    p ∣ 1 + ∑ i ∈ Finset.Ioo 0 p, i ^ (p - 1 : ℕ) := by
  letI : Fact p.Prime := ⟨hp⟩
  have hcast : ((1 + ∑ i ∈ Finset.Ioo 0 p, i ^ (p - 1 : ℕ) : ℕ) : ZMod p) = 0 := by
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_sum, Nat.cast_pow, Nat.cast_ofNat]
    have hterm : ∀ i ∈ Finset.Ioo 0 p, (i : ZMod p) ^ (p - 1 : ℕ) = 1 := by
      intro i hi
      have hi0 : 0 < i := (Finset.mem_Ioo.mp hi).1
      have hip : i < p := (Finset.mem_Ioo.mp hi).2
      have hne : (i : ZMod p) ≠ 0 := by
        intro hz
        exact (Nat.not_dvd_of_pos_of_lt hi0 hip) ((ZMod.natCast_eq_zero_iff i p).1 hz)
      exact ZMod.pow_card_sub_one_eq_one hne
    rw [Finset.sum_congr rfl hterm]
    simp [Nat.card_Ioo]
    rw [Nat.cast_sub (by exact hp.one_le)]
    simp
  exact (ZMod.natCast_eq_zero_iff _ p).1 hcast

theorem solution (p : ℕ) (hp : 2 ≤ p) :
    p.Prime ↔ p ∣ 1 + ∑ i ∈ Finset.Ioo 0 p, i ^ (p - 1) := by
  constructor
  · exact prime_dvd_sum p
  · intro hdiv
    exact giuga_conjecture_arith p hp ((giuga_criterion p hp).1 hdiv)
