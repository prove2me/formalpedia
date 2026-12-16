-- Prove2me | solution 1 for AfifurrahmanWicaksono2026.Mtup_eq_sum
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T01:06:27.007995+00:00
-- url     : https://prove2.me/submissions/90c96fba-aec3-40bb-b006-8304d04d6a4a

import Definitions.hex_ce.hex_13.Def_AfifurrahmanWicaksono2026_Defs
import Mathlib
open AfifurrahmanWicaksono2026

open Polynomial

theorem solution (H : ℕ) :
    (Mtup H : ℤ) = ∑ x ∈ (Finset.Icc 1 H ×ˢ Finset.Icc 1 H).filter (fun x => IsSquare (x.1 * x.2)),
      (2 * (H : ℤ) + 1 - 2 * (Nat.sqrt (x.1 * x.2) : ℤ)) := by
  classical
  set R := (Finset.Icc 1 H ×ˢ Finset.Icc 1 H).filter (fun x : ℕ × ℕ => IsSquare (x.1 * x.2)) with hR
  have hsq : ∀ x ∈ R, Nat.sqrt (x.1 * x.2) * Nat.sqrt (x.1 * x.2) = x.1 * x.2 ∧
      1 ≤ Nat.sqrt (x.1 * x.2) ∧ Nat.sqrt (x.1 * x.2) ≤ H := by
    intro x hx
    simp only [hR, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hx
    obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, s, hs⟩ := hx
    rw [hs, Nat.sqrt_eq]
    refine ⟨rfl, ?_, ?_⟩
    · rcases Nat.eq_zero_or_pos s with h | h
      · subst h; simp at hs; omega
      · exact h
    · by_contra hc; push_neg at hc
      have : H * H < s * s := Nat.mul_self_lt_mul_self hc
      have : x.1 * x.2 ≤ H * H := Nat.mul_le_mul h2 h4
      omega
  let T := R.sigma (fun x => Finset.Icc (-((H:ℤ) - Nat.sqrt (x.1 * x.2))) ((H:ℤ) - Nat.sqrt (x.1 * x.2)))
  have hcardT : ((T.card : ℕ) : ℤ) = ∑ x ∈ R, (2 * (H : ℤ) + 1 - 2 * (Nat.sqrt (x.1 * x.2) : ℤ)) := by
    rw [Finset.card_sigma, Nat.cast_sum]
    refine Finset.sum_congr rfl (fun x hx => ?_)
    rw [Int.card_Icc]
    have := (hsq x hx).2.2
    rw [Int.toNat_of_nonneg (by omega)]
    ring
  rw [← hcardT]
  congr 1
  unfold Mtup
  refine Finset.card_bij' (fun a _ => (⟨(a.2.1.toNat, a.2.2.1.toNat), a.1⟩ : Σ _ : ℕ × ℕ, ℤ))
    (fun b _ => (b.2, (b.1.1 : ℤ), (b.1.2 : ℤ), (Nat.sqrt (b.1.1 * b.1.2) : ℤ))) ?_ ?_ ?_ ?_
  · rintro ⟨α, q, r, p⟩ ha
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at ha
    obtain ⟨⟨⟨hα1, hα2⟩, ⟨hq1, hq2⟩, ⟨hr1, hr2⟩, ⟨hp1, hp2⟩⟩, hpqr, hpa⟩ := ha
    have hsq' : q.toNat * r.toNat = p.toNat * p.toNat := by
      have : ((q.toNat * r.toNat : ℕ) : ℤ) = ((p.toNat * p.toNat : ℕ) : ℤ) := by
        push_cast
        rw [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega)]
        rw [← hpqr]; ring
      exact_mod_cast this
    have hs : Nat.sqrt (q.toNat * r.toNat) = p.toNat := by rw [hsq', Nat.sqrt_eq]
    simp only [T, Finset.mem_sigma, hR, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    refine ⟨⟨⟨⟨by omega, by omega⟩, by omega, by omega⟩, ⟨p.toNat, hsq'⟩⟩, ?_⟩
    rw [hs, Int.toNat_of_nonneg (by omega)]
    constructor <;> omega
  · rintro ⟨⟨q, r⟩, α⟩ hb
    have hb' := hb
    simp only [T, Finset.mem_sigma] at hb'
    obtain ⟨hx, hα⟩ := hb'
    obtain ⟨hss, hs1, hsH⟩ := hsq _ hx
    simp only [hR, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hx
    simp only [Finset.mem_Icc] at hα
    simp only at hss hs1 hsH
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    refine ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, ?_, ?_⟩
    · have : ((Nat.sqrt (q * r) * Nat.sqrt (q * r) : ℕ) : ℤ) = ((q * r : ℕ) : ℤ) := by rw [hss]
      push_cast at this; rw [← this]; ring
    · omega
  · rintro ⟨α, q, r, p⟩ ha
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at ha
    obtain ⟨⟨⟨hα1, hα2⟩, ⟨hq1, hq2⟩, ⟨hr1, hr2⟩, ⟨hp1, hp2⟩⟩, hpqr, hpa⟩ := ha
    have hsq' : q.toNat * r.toNat = p.toNat * p.toNat := by
      have : ((q.toNat * r.toNat : ℕ) : ℤ) = ((p.toNat * p.toNat : ℕ) : ℤ) := by
        push_cast
        rw [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega)]
        rw [← hpqr]; ring
      exact_mod_cast this
    simp only [hsq', Nat.sqrt_eq, Int.toNat_of_nonneg (show (0:ℤ) ≤ q by omega),
      Int.toNat_of_nonneg (show (0:ℤ) ≤ r by omega), Int.toNat_of_nonneg (show (0:ℤ) ≤ p by omega)]
  · rintro ⟨⟨q, r⟩, α⟩ _
    simp


