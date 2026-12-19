-- Prove2me | solution 1 for PrimeGaps.gaps246
-- status  : ACCEPTED   (prove)
-- author  : @adnan.ahmad
-- created : 2026-12-19T00:55:03.239576+00:00
-- url     : https://prove2.me/submissions/be69b544-6bbd-4845-a802-c418b74b7a8b

import Definitions.hex_22.hex_4a.Def_AhmadPrecedingGapBasics
import Theorems.hex_6f.hex_e5.Thm_PrimeGaps_meets_of_DHL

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









private theorem card_dilate {q : ℕ} (hq : 0 < q) (s : Finset ℤ) :
    (dilate q s).card = s.card := by
  apply card_image_of_injective
  exact fun _ _ h => mul_left_cancel₀ (show (q : ℤ) ≠ 0 by omega) h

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

private theorem small_bucket (hp : 0 < p) (h : s.card < p * (a + 1)) :
    ∃ r < p, (bucket s p r).card ≤ a := by
  by_contra! hbad
  have b : ∑ _r ∈ range p, (a + 1) ≤ ∑ r ∈ range p, (bucket s p r).card :=
    sum_le_sum (fun r hr => hbad r (mem_range.mp hr))
  rw [bucket_sum s hp, sum_const, card_range, nsmul_eq_mul, Nat.cast_id] at b
  omega

private theorem miss_large (h : s.card < p) : Miss s p := by
  obtain ⟨r, hr, hc⟩ := small_bucket (s := s) (a := 0) (p := p) (by omega) (by simpa)
  refine ⟨r, hr, fun x hx he => ?_⟩
  have ht : 0 < (bucket s p r).card := card_pos.mpr ⟨x, mem_filter.mpr ⟨hx, he⟩⟩
  omega















end PrimeGaps
end

section
/-! Extracting 50 admissible offsets from arbitrary integer sets.
The continuation in each step handles every subset of the new size. -/
namespace PrimeGaps
open Finset
variable {s : Finset ℤ} {m n p q : ℕ} {ps : List ℕ}























set_option maxRecDepth 4096 in
private theorem primes_complete : ∀ k : Fin 51, k.val.Prime → k.val ∈ primes50 := by
  decide +kernel

private theorem admissible_of_small (hs : s.card ≤ 50)
    (hm : ∀ p ∈ primes50, Miss s p) : Admissible s := by
  intro p hp
  by_cases h : p ≤ 50
  · exact hm p (primes_complete ⟨p,by omega⟩ hp)
  · exact miss_large (by omega)





private theorem miss_factor (s : Finset ℤ) (hp : 1 < p) (h : p ∣ q) : Miss (dilate q s) p := by
  refine ⟨1,hp,?_⟩
  intro x hx
  obtain ⟨y,_,rfl⟩ := mem_image.mp hx
  have hdiv : (p : ℤ) ∣ (q : ℤ) * y :=
    dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr h) y
  simp [res, Int.emod_eq_zero_of_dvd hdiv]









end PrimeGaps
end

section
/-! Difference-set transfer and quantitative lower density.
The uniform inequality with a fixed error D implies the stated lower
Banach density without any interchange of limits. -/
namespace PrimeGaps
open Finset
variable {E T : ℕ → Prop} {r q : ℕ}









private theorem sub_dilate {x y : ℤ} (q : ℕ) (h : x < y) :
    ((q : ℤ)*y - (q : ℤ)*x).toNat = q * (y-x).toNat := by
  rw [← mul_sub]
  have e : y - x = ((y-x).toNat : ℤ) := by omega
  conv => lhs; rw [e, ← Int.natCast_mul, Int.toNat_natCast]






















end PrimeGaps
end

section
/-! Congruence construction. Each new exclusion refines an arithmetic
progression by a fresh prime. Bézout's identity supplies the refinement.
No primality-distribution hypothesis is used in this file. -/
namespace PrimeGaps
open Finset





private theorem res_eq_iff {p : ℕ} (hp : 0 < p) (x y : ℤ) :
    res p x = res p y ↔ (p : ℤ) ∣ x-y := by
  have h1 := Int.emod_nonneg x (by omega : (p:ℤ) ≠ 0)
  have h2 := Int.emod_nonneg y (by omega : (p:ℤ) ≠ 0)
  have hh : x % (p:ℤ) = y % (p:ℤ) ↔ (p:ℤ) ∣ x-y := by
    rw [eq_comm]; exact Int.modEq_iff_dvd
  rw [← hh]
  unfold res
  omega

private theorem res_of_lt {p r : ℕ} (hr : r < p) : res p (r : ℤ) = r := by
  unfold res
  rw [← Int.natCast_emod, Nat.mod_eq_of_lt hr, Int.toNat_natCast]










end PrimeGaps
end

section
/-! Explicit witness tuples. The numerical certificates below use kernel
reduction, not a native decision oracle. -/
namespace PrimeGaps
open Finset
variable {s : Finset ℤ} {q a k L : ℕ}

private theorem admissible_dilate (ha : Admissible s) (a : ℕ) :
    Admissible (dilate a s) := by
  intro p hp
  by_cases hd : p ∣ a
  · exact miss_factor s hp.one_lt hd
  obtain ⟨r, hr, hm⟩ := ha p hp
  refine ⟨res p ((a:ℤ)*r),res_lt hp.pos _,?_⟩
  intro x hx he
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
  have div := (res_eq_iff hp.pos _ _).mp he
  rw [← mul_sub] at div
  rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd div with hd' | hd'
  · exact hd (Int.natCast_dvd_natCast.mp hd')
  · exact hm y hy (((res_eq_iff hp.pos y r).mpr hd').trans (res_of_lt hr))



private theorem tuple_of_residues (r : ℕ → ℕ) (hk : k ≤ 50)
    (h : s.card = k ∧ 0 < q ∧ (∀ x ∈ s, 0 ≤ x ∧ x ≤ (L:ℤ)) ∧
       ∀ p ∈ primes50, r p < p ∧ ∀ x ∈ s, res p ((q:ℤ)*x) ≠ r p) :
    Tuple s q k L := by
  obtain ⟨hc,hq,hb,hm⟩ := h
  refine ⟨hc,hq,hb,admissible_of_small (by rw [card_dilate hq, hc]; exact hk) ?_⟩
  intro p hp
  refine ⟨r p,(hm p hp).1,?_⟩
  intro y hy
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  exact (hm p hp).2 x hx

private theorem Tuple.list_hit (h : Tuple s q k L) (sieve : DHL k) (ha : 0 < a) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ L ∧ PreGap (q * a * j) := by
  have hc : (dilate a (dilate q s)).card = k := by
    rw [card_dilate ha,card_dilate h.scale,h.size]
  obtain ⟨x,hx,y,hy,hl,hp⟩ := meets_of_DHL sieve _ hc (admissible_dilate h.adm a)
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hv
  have huv := lt_of_mul_lt_mul_left hl (Int.natCast_nonneg a)
  have hij := lt_of_mul_lt_mul_left huv (Int.natCast_nonneg q)
  have bi := h.bound i hi
  have bj := h.bound j hj
  rw [sub_dilate a huv, sub_dilate q hij, ← Nat.mul_assoc,Nat.mul_comm a q] at hp
  exact ⟨(j-i).toNat,by omega,by omega,hp⟩

set_option maxRecDepth 8192
set_option maxHeartbeats 6000000





private theorem tuple246 : Tuple K246 2 50 123 := by
  apply tuple_of_residues omit246 (by decide)
  decide +kernel

theorem gaps246 (sieve : DHL 50) (ha : 0 < a) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ 123 ∧ PreGap (2 * a * j) :=
  tuple246.list_hit sieve ha





















end PrimeGaps
end

theorem solution : ∀ {a : ℕ}, PrimeGaps.DHL 50 → 0 < a → ∃ j, 1 ≤ j ∧ j ≤ 123 ∧ PrimeGaps.PreGap (2 * a * j) := @PrimeGaps.gaps246
