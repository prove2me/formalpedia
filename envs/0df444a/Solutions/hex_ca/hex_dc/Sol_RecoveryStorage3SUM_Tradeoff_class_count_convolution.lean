-- Prove2me | solution 1 for RecoveryStorage3SUM.Tradeoff.class_count_convolution
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:53:55.504897+00:00
-- url     : https://prove2.me/submissions/ee3864da-4903-4fa9-b613-f25c24d18d81

import Mathlib
set_option autoImplicit false
theorem solution (A B : Finset ℤ) (p r : ℤ) (hp : 0 < p) :
    ((A ×ˢ B).filter (fun x => (x.1 + x.2) % p = r % p)).card =
      ∑ u ∈ Finset.Ico 0 p,
        (A.filter (fun a => a % p = u)).card * (B.filter (fun b => b % p = (r - u) % p)).card := by
  have hmaps : ∀ x ∈ (A ×ˢ B).filter (fun x => (x.1 + x.2) % p = r % p),
      x.1 % p ∈ Finset.Ico 0 p := fun x _ =>
    Finset.mem_Ico.mpr ⟨Int.emod_nonneg _ hp.ne', Int.emod_lt_of_pos _ hp⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  apply Finset.sum_congr rfl
  intro u hu
  have hu' := Finset.mem_Ico.mp hu
  rw [← Finset.card_product]
  congr 1
  ext ⟨a, b⟩
  simp only [Finset.mem_filter, Finset.mem_product]
  constructor
  · rintro ⟨⟨⟨ha, hb⟩, hs⟩, hau⟩
    refine ⟨⟨ha, hau⟩, hb, ?_⟩
    have h1 : (a + b) ≡ r [ZMOD p] := hs
    have h2 : a ≡ u [ZMOD p] := by
      show a % p = u % p
      rw [hau, Int.emod_eq_of_lt hu'.1 hu'.2]
    have h3 : b ≡ r - u [ZMOD p] := by
      have := Int.ModEq.sub h1 h2
      simpa using this
    exact h3
  · rintro ⟨⟨ha, hau⟩, hb, hbu⟩
    refine ⟨⟨⟨ha, hb⟩, ?_⟩, hau⟩
    have h2 : a ≡ u [ZMOD p] := by
      show a % p = u % p
      rw [hau, Int.emod_eq_of_lt hu'.1 hu'.2]
    have h3 : b ≡ r - u [ZMOD p] := hbu
    have := Int.ModEq.add h2 h3
    have h4 : a + b ≡ r [ZMOD p] := by simpa using this
    exact h4
