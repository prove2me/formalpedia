-- Prove2me | solution 1 for PrimeGaps.overlap_sixty
-- status  : ACCEPTED   (prove)
-- author  : @adnan.ahmad
-- created : 2026-12-19T00:50:41.913911+00:00
-- url     : https://prove2.me/submissions/bbd2e3a0-7bc7-4849-b2dd-d2fa823583c9

import Definitions.hex_22.hex_4a.Def_AhmadPrecedingGapBasics

set_option autoImplicit false
section
/-! Common definitions. A finite set of integers has no repeated entries.
Residues are represented by natural numbers from 0 to p - 1. -/
namespace PrimeGaps
open Finset



private theorem res_lt {p : ℕ} (hp : 0 < p) (x : ℤ) : res p x < p := by
  have h := Int.emod_lt_of_pos x (show (0:ℤ) < p by omega)
  unfold res
  omega











end PrimeGaps
end

section
/-! A simultaneous residue deletion saves one element. We mark every point
when a class is strictly cheaper than budget. Otherwise we mark exactly
the points lying in a class of minimum allowed size. -/
namespace PrimeGaps
open Finset
variable {s : Finset ℤ} {p a : ℕ}



private theorem bucket_sum (s : Finset ℤ) (hp : 0 < p) :
    ∑ r ∈ range p, (bucket s p r).card = s.card :=
  (card_eq_sum_card_fiberwise (s := s) (t := range p) (f := res p)
    (fun x _ => mem_range.mpr (res_lt hp x))).symm







private theorem marked_sub (s : Finset ℤ) (p a : ℕ) : marked s p a ⊆ s :=
  filter_subset _ _

/-- The arithmetic hypotheses isolate the finite weight checks from the
double-counting proof. The intended weight is a * ((a+1)*p - m). -/
private theorem marked_bound {m w : ℕ} (hs : s.card = m) (hp : 0 < p)
    (hw : w ≤ m) (hb : w + a * m ≤ p * (a * (a+1))) :
    w ≤ (marked s p a).card := by
  classical
  by_cases cheap : ∃ r < p, (bucket s p r).card < a
  · obtain ⟨r, hr, hc⟩ := cheap
    have sub : s ⊆ marked s p a := fun x hx =>
      mem_filter.mpr ⟨hx, r, hr, hc.le, Or.inl hc⟩
    exact (show w ≤ s.card by omega).trans (card_le_card sub)
  push Not at cheap
  have per (r : ℕ) (hr : r ∈ range p) :
      a * (a + 1) ≤ a * (bucket s p r).card + (bucket (marked s p a) p r).card := by
    have hr' := mem_range.mp hr
    have h := cheap r hr'
    by_cases hmin : (bucket s p r).card = a
    · have sub : bucket s p r ⊆ bucket (marked s p a) p r := by
        intro x hx
        have hx' := mem_filter.mp hx
        exact mem_filter.mpr ⟨mem_filter.mpr
          ⟨hx'.1, r, hr', hmin.le, Or.inr hx⟩, hx'.2⟩
      have hh := card_le_card sub
      rw [hmin, Nat.mul_add, Nat.mul_one]
      omega
    · exact (Nat.mul_le_mul_left a (by omega : a+1 ≤ (bucket s p r).card)).trans
        (Nat.le_add_right _ _)
  have hh := sum_le_sum per
  rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_id, sum_add_distrib, ← mul_sum,
      bucket_sum _ hp, bucket_sum _ hp, hs] at hh
  omega



private theorem joint_of_overlap {b q n : ℕ}
    (ho : ¬ Disjoint (marked s p a) (marked s q b))
    (h : n + a + b ≤ s.card + 1) : Joint s p q n := by
  classical
  obtain ⟨x, hx, hy⟩ := not_disjoint_iff.mp ho
  obtain ⟨r, hr, hr1, hr2⟩ := (mem_filter.mp hx).2
  obtain ⟨u, hu, hu1, hu2⟩ := (mem_filter.mp hy).2
  let c := bucket s p r
  let d := bucket s q u
  have bound : n + (c ∪ d).card ≤ s.card := by
    have h1 := card_union_le c d
    have h2 := card_union_add_card_inter c d
    change c.card ≤ a at hr1
    change d.card ≤ b at hu1
    rcases hr2 with hc | hc
    · change c.card < a at hc
      omega
    rcases hu2 with hd | hd
    · change d.card < b at hd
      omega
    have := card_pos.mpr (show (c ∩ d).Nonempty from ⟨x, mem_inter.mpr ⟨hc, hd⟩⟩)
    omega
  have hh := le_card_sdiff (c ∪ d) s
  obtain ⟨t, ht, htn⟩ := exists_subset_card_eq (show n ≤ (s \ (c ∪ d)).card by omega)
  refine ⟨t, ht.trans sdiff_subset, htn, ⟨r, hr, ?_⟩, ⟨u, hu, ?_⟩⟩
  · intro y hy he
    have hys := mem_sdiff.mp (ht hy)
    exact hys.2 (mem_union.mpr (Or.inl (mem_filter.mpr ⟨hys.1, he⟩)))
  · intro y hy he
    have hys := mem_sdiff.mp (ht hy)
    exact hys.2 (mem_union.mpr (Or.inr (mem_filter.mpr ⟨hys.1, he⟩)))



theorem overlap_sixty (hs : s.card = 60) :
    Joint s 11 37 55 ∨ Joint s 11 41 55 ∨ Joint s 37 41 59 := by
  by_cases h1 : Disjoint (marked s 11 5) (marked s 37 1)
  · by_cases h2 : Disjoint (marked s 11 5) (marked s 41 1)
    · by_cases h3 : Disjoint (marked s 37 1) (marked s 41 1)
      · have hx := marked_bound (p:=11) (a:=5) (w:=30) hs (by decide) (by decide) (by decide)
        have hy := marked_bound (p:=37) (a:=1) (w:=14) hs (by decide) (by decide) (by decide)
        have hz := marked_bound (p:=41) (a:=1) (w:=22) hs (by decide) (by decide) (by decide)
        have h := card_le_card (union_subset
          (union_subset (marked_sub s 11 5) (marked_sub s 37 1)) (marked_sub s 41 1))
        rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨h2,h3⟩),
            card_union_of_disjoint h1] at h
        omega
      · exact Or.inr (Or.inr (joint_of_overlap h3 (by omega)))
    · exact Or.inr (Or.inl (joint_of_overlap h2 (by omega)))
  · exact Or.inl (joint_of_overlap h1 (by omega))

end PrimeGaps
end

theorem solution : ∀ {s : Finset ℤ}, s.card = 60 → PrimeGaps.Joint s 11 37 55 ∨ PrimeGaps.Joint s 11 41 55 ∨ PrimeGaps.Joint s 37 41 59 := @PrimeGaps.overlap_sixty
