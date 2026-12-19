-- Prove2me | solution 1 for P11_FourMoments
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-18T21:49:55.225417+00:00
-- url     : https://prove2.me/submissions/ea4b774f-6a9b-41d6-a80f-a71f996f0dcb

import Definitions.hex_c8.hex_c5.Def_P11_FourMomentsModel

namespace P11FourMoments

theorem pointwise (z : ℤ) (hz : z ≤ 4 ∨ 8 ≤ z) : 12 * z - 32 ≤ z^2 := by
  have hp : 0 ≤ (z - 4) * (z - 8) := by
    rcases hz with h | h
    · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    · exact Int.mul_nonneg (by omega) (by omega)
  rw [sub_mul, mul_sub, mul_sub, mul_comm z 8] at hp
  rw [sq]
  omega

theorem lower {X : Type} [Fintype X] (c : X → ℤ) (h : ∀ x, c x ≤ 4 ∨ 8 ≤ c x) :
    12 * (∑ x, c x) - 32 * (Fintype.card X : ℤ) ≤ ∑ x, (c x)^2 := by
  have hs : (∑ x, (12 * c x - 32)) ≤ ∑ x, (c x)^2 :=
    Finset.sum_le_sum fun x _ => pointwise (c x) (h x)
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_comm _ (32 : ℤ)] at hs
  exact hs

theorem meanSix {X : Type} [Fintype X] (c : X → ℤ) (h : ∀ x, c x ≤ 4 ∨ 8 ≤ c x)
    (h1 : (∑ x, c x) = 6 * (Fintype.card X : ℤ)) :
    40 * (Fintype.card X : ℤ) ≤ ∑ x, (c x)^2 := by
  have hs := lower c h
  rw [h1] at hs
  omega

end P11FourMoments

open P11FourMoments

theorem solution : P11FourMoments.Statement := by
  refine ⟨lower, meanSix, ?_, ?_⟩
  · intro X _ _ c h h1 h2
    have gap (x : X) : c x ≤ 4 ∨ 8 ≤ c x := by
      have hx := h x
      unfold fourValues at hx
      omega
    have hs := meanSix c gap h1
    have hn : 0 < Fintype.card X := Fintype.card_pos
    omega
  · refine ⟨fun b => if b then 8 else 4, ?_, ?_, ?_⟩
    · intro b; cases b <;> unfold fourValues <;> decide
    · rw [Fintype.sum_bool, Fintype.card_bool]; decide
    · rw [Fintype.sum_bool, Fintype.card_bool]; decide
