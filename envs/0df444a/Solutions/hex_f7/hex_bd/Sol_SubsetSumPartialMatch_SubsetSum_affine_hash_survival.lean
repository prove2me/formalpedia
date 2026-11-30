-- Prove2me | solution 1 for SubsetSumPartialMatch.SubsetSum.affine_hash_survival
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T16:36:15.325144+00:00
-- url     : https://prove2.me/submissions/5482e9d6-0286-4c59-ace9-6e2019a6f69f

import Mathlib
import Definitions.hex_97.hex_9b.Def_SubsetSumPartialMatch_SubsetSum_Hash
open Finset

-- bijection lemma
theorem sum_odd_reindex (u : ℕ) (x D : ℤ) (hD : Odd D) (F : ℤ → ℕ) :
    ∑ α ∈ range (2 ^ u), F ((x + (α : ℤ) * D) % (2 ^ u : ℤ)) =
      ∑ y ∈ range (2 ^ u), F (y : ℤ) := by
  have hp : (0 : ℤ) < 2 ^ u := by positivity
  set g : ℕ → ℕ := fun α => ((x + (α : ℤ) * D) % (2 ^ u : ℤ)).toNat with hg
  have hgval : ∀ α, ((g α : ℕ) : ℤ) = (x + (α : ℤ) * D) % (2 ^ u : ℤ) := by
    intro α; simp only [hg]; rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hp.ne')]
  have hcop : IsCoprime ((2:ℤ) ^ u) D := by
    apply IsCoprime.pow_left
    rw [Prime.coprime_iff_not_dvd Int.prime_two]
    exact fun h => (Int.not_even_iff_odd.mpr hD) (even_iff_two_dvd.mpr h)
  have hinj : Set.InjOn g (range (2 ^ u)) := by
    intro a ha b hb hab
    simp only [coe_range, Set.mem_Iio] at ha hb
    have h1 : (x + (a : ℤ) * D) % (2 ^ u : ℤ) = (x + (b : ℤ) * D) % (2 ^ u : ℤ) := by
      rw [← hgval, ← hgval, hab]
    have h2 : (2 ^ u : ℤ) ∣ ((a : ℤ) - b) * D := by
      have := Int.ModEq.dvd h1.symm
      have e : x + (a:ℤ) * D - (x + (b:ℤ) * D) = ((a : ℤ) - b) * D := by ring
      rwa [e] at this
    have h3 := hcop.dvd_of_dvd_mul_right h2
    have ha' : (a : ℤ) < 2 ^ u := by exact_mod_cast ha
    have hb' : (b : ℤ) < 2 ^ u := by exact_mod_cast hb
    obtain ⟨c, hc⟩ := h3
    have : c = 0 := by
      rcases lt_trichotomy c 0 with h | h | h
      · nlinarith
      · exact h
      · nlinarith
    subst this
    omega
  have himg : (range (2 ^ u)).image g = range (2 ^ u) := by
    apply eq_of_subset_of_card_le
    · intro y hy
      simp only [mem_image, mem_range] at hy ⊢
      obtain ⟨α, _, rfl⟩ := hy
      have h2 := Int.emod_lt_of_pos (x + (α : ℤ) * D) hp
      have h3 : ((g α : ℕ) : ℤ) < (2:ℤ) ^ u := by rw [hgval]; exact h2
      exact_mod_cast h3
    · rw [card_image_of_injOn hinj]
  calc ∑ α ∈ range (2 ^ u), F ((x + (α : ℤ) * D) % (2 ^ u : ℤ))
      = ∑ α ∈ range (2 ^ u), F ((g α : ℕ) : ℤ) := by
        apply sum_congr rfl; intro α _; rw [hgval]
    _ = ∑ y ∈ (range (2 ^ u)).image g, F (y : ℤ) := by
        rw [sum_image hinj]
    _ = _ := by rw [himg]

theorem sum_lt_pow (u v : ℕ) (hvu : v ≤ u) :
    ∑ y ∈ range (2 ^ u), (if ((y : ℕ) : ℤ) < (2:ℤ) ^ v then 1 else 0) = 2 ^ v := by
  rw [← card_filter]
  have : (range (2 ^ u)).filter (fun y : ℕ => ((y : ℕ) : ℤ) < (2:ℤ) ^ v) = range (2 ^ v) := by
    ext y
    simp only [mem_filter, mem_range]
    have h := Nat.pow_le_pow_right (by norm_num : 0 < 2) hvu
    constructor
    · rintro ⟨_, h2⟩; exact_mod_cast h2
    · intro h1; exact ⟨by omega, by exact_mod_cast h1⟩
  rw [this, card_range]

theorem count_odd (u v : ℕ) (hvu : v ≤ u) (x D : ℤ) (hD : Odd D) :
    ∑ α ∈ range (2 ^ u), (if (x + (α : ℤ) * D) % (2 ^ u : ℤ) < (2:ℤ) ^ v then 1 else 0) = 2 ^ v := by
  have := sum_odd_reindex u x D hD (fun y => if y < (2:ℤ) ^ v then 1 else 0)
  rw [this, sum_lt_pow u v hvu]

theorem half_mod (P Q y b : ℤ) (hP : 0 < P) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    (2 * y + b) % (2 * P) < 2 * Q ↔ y % P < Q := by
  have hy := Int.emod_add_mul_ediv y P
  have hr0 := Int.emod_nonneg y hP.ne'
  have hr1 := Int.emod_lt_of_pos y hP
  have e : 2 * y + b = (2 * (y % P) + b) + (2 * P) * (y / P) := by
    linear_combination (-2 : ℤ) * hy
  rw [e, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
  omega

theorem count_main (v : ℕ) : ∀ (u : ℕ), v ≤ u → ∀ (x D : ℤ), D ≠ 0 → |D| < (2:ℤ) ^ v →
    ∑ α ∈ range (2 ^ u), (if (x + (α : ℤ) * D) % (2 ^ u : ℤ) < (2:ℤ) ^ v then 1 else 0) = 2 ^ v := by
  induction v with
  | zero =>
    intro u _ x D hD hDv
    simp at hDv
    exact absurd (abs_pos.mpr hD) (by omega)
  | succ v ih =>
    intro u hvu x D hD hDv
    rcases Int.even_or_odd D with hev | hodd
    · obtain ⟨D', hD'⟩ := hev
      have hD2 : D = 2 * D' := by omega
      obtain ⟨u', rfl⟩ : ∃ u', u = u' + 1 := ⟨u - 1, by omega⟩
      have hD'0 : D' ≠ 0 := by omega
      have hD'v : |D'| < (2:ℤ) ^ v := by
        rw [pow_succ] at hDv; rw [hD2, abs_mul] at hDv; simp at hDv; linarith
      have hP : (0:ℤ) < 2 ^ u' := by positivity
      have key : ∀ α : ℕ, ((x + (α : ℤ) * D) % (2 ^ (u' + 1) : ℤ) < (2:ℤ) ^ (v + 1) ↔
          (x / 2 + (α : ℤ) * D') % (2 ^ u' : ℤ) < (2:ℤ) ^ v) := by
        intro α
        have hx := Int.emod_add_mul_ediv x 2
        have e : x + (α : ℤ) * D = 2 * (x / 2 + (α : ℤ) * D') + x % 2 := by
          rw [hD2]; linear_combination (-1 : ℤ) * hx
        rw [e, pow_succ, pow_succ, mul_comm _ (2:ℤ), mul_comm _ (2:ℤ)]
        exact half_mod _ _ _ _ hP (Int.emod_nonneg _ (by norm_num)) (by omega)
      have per : ∀ α : ℕ, (x / 2 + ((2 ^ u' + α : ℕ) : ℤ) * D') % (2 ^ u' : ℤ) =
          (x / 2 + (α : ℤ) * D') % (2 ^ u' : ℤ) := by
        intro α
        push_cast
        have : x / 2 + (2 ^ u' + (α:ℤ)) * D' = (x / 2 + (α : ℤ) * D') + (2 ^ u') * D' := by ring
        rw [this, Int.add_mul_emod_self_left]
      rw [pow_succ, mul_two, sum_range_add]
      simp_rw [key, per]
      rw [ih u' (by omega) _ _ hD'0 hD'v, pow_succ, mul_two]
    · exact count_odd u (v + 1) hvu x D hodd

open SubsetSumPartialMatch.SubsetSum

instance survDec (p q α β : ℕ) (k : ℤ) : Decidable (Survives p q α β k) :=
  inferInstanceAs (Decidable (_ < _))

theorem card_prod_filter (p : ℕ) (P : ℕ → ℕ → Prop) [∀ a b, Decidable (P a b)]
    (inst : DecidablePred fun ab : ℕ × ℕ => P ab.1 ab.2) :
    (@Finset.filter _ (fun ab : ℕ × ℕ => P ab.1 ab.2) inst (range p ×ˢ range p)).card =
      ∑ α ∈ range p, ∑ β ∈ range p, (if P α β then 1 else 0) := by
  rw [card_filter, sum_product]
  apply sum_congr rfl; intro α _; apply sum_congr rfl; intro β _
  by_cases h : P α β <;> simp [h]

theorem count_single (u v : ℕ) (hvu : v ≤ u) (k : ℤ) :
    ∑ α ∈ range (2 ^ u), ∑ β ∈ range (2 ^ u),
      (if Survives (2 ^ u) (2 ^ v) α β k then 1 else 0) = 2 ^ u * 2 ^ v := by
  have : ∀ α ∈ range (2 ^ u), ∑ β ∈ range (2 ^ u),
      (if Survives (2 ^ u) (2 ^ v) α β k then 1 else 0) = 2 ^ v := by
    intro α _
    have h := count_odd u v hvu ((α : ℤ) * k) 1 odd_one
    refine Eq.trans ?_ h
    apply sum_congr rfl; intro β _
    simp only [Survives, mul_one]
    push_cast
    rfl
  rw [sum_congr rfl this, sum_const, card_range, smul_eq_mul]

theorem count_pair (u v : ℕ) (hvu : v ≤ u) (k₁ k₂ : ℤ) (h0 : 0 < |k₁ - k₂|)
    (hq : |k₁ - k₂| < 2 ^ v) :
    ∑ α ∈ range (2 ^ u), ∑ β ∈ range (2 ^ u),
      (if Survives (2 ^ u) (2 ^ v) α β k₁ ∧ Survives (2 ^ u) (2 ^ v) α β k₂ then 1 else 0) =
        2 ^ v * 2 ^ v := by
  set D := k₂ - k₁ with hDdef
  have hD0 : D ≠ 0 := by
    intro h; rw [hDdef] at h
    have : k₁ - k₂ = 0 := by linarith
    rw [this] at h0; simp at h0
  have hDq : |D| < (2:ℤ) ^ v := by rw [hDdef, abs_sub_comm]; exact hq
  have step1 : ∀ α ∈ range (2 ^ u), ∑ β ∈ range (2 ^ u),
      (if Survives (2 ^ u) (2 ^ v) α β k₁ ∧ Survives (2 ^ u) (2 ^ v) α β k₂ then 1 else 0) =
      ∑ y ∈ range (2 ^ u), (if ((y : ℕ) : ℤ) < (2:ℤ) ^ v then
        (if (((y : ℕ) : ℤ) + (α : ℤ) * D) % (2 ^ u : ℤ) < (2:ℤ) ^ v then 1 else 0) else 0) := by
    intro α _
    have h := sum_odd_reindex u ((α : ℤ) * k₁) 1 odd_one
      (fun y => if y < (2:ℤ) ^ v then
        (if (y + (α : ℤ) * D) % (2 ^ u : ℤ) < (2:ℤ) ^ v then 1 else 0) else 0)
    refine Eq.trans ?_ h
    apply sum_congr rfl; intro β _
    have e : ((α:ℤ) * k₁ + (β : ℤ) * 1) % 2 ^ u + (α : ℤ) * D ≡ (α : ℤ) * k₂ + β
        [ZMOD 2 ^ u] := by
      have : (α:ℤ) * k₂ + β = ((α:ℤ) * k₁ + (β : ℤ) * 1) + (α : ℤ) * D := by rw [hDdef]; ring
      rw [this]
      exact Int.ModEq.add_right _ (Int.mod_modEq _ _)
    have e2 : (((α:ℤ) * k₁ + (β : ℤ) * 1) % 2 ^ u + (α : ℤ) * D) % 2 ^ u =
        ((α : ℤ) * k₂ + β) % 2 ^ u := e
    simp only [Survives, mul_one, e2]
    push_cast
    simp only [mul_one] at e2 ⊢
    by_cases h1 : ((α:ℤ) * k₁ + β) % 2 ^ u < 2 ^ v <;>
      by_cases h2 : ((α:ℤ) * k₂ + β) % 2 ^ u < 2 ^ v <;> simp [h1, h2, e2]
  rw [sum_congr rfl step1, sum_comm]
  have step2 : ∀ y ∈ range (2 ^ u), ∑ α ∈ range (2 ^ u), (if ((y : ℕ) : ℤ) < (2:ℤ) ^ v then
        (if (((y : ℕ) : ℤ) + (α : ℤ) * D) % (2 ^ u : ℤ) < (2:ℤ) ^ v then 1 else 0) else 0) =
      if ((y : ℕ) : ℤ) < (2:ℤ) ^ v then 2 ^ v else 0 := by
    intro y _
    by_cases hy : ((y : ℕ) : ℤ) < (2:ℤ) ^ v
    · simp only [hy, if_true]; exact count_main v u hvu _ D hD0 hDq
    · simp [hy]
  rw [sum_congr rfl step2, ← sum_lt_pow u v hvu, sum_mul]
  apply sum_congr rfl; intro y _; split_ifs <;> simp

theorem solution (u v : ℕ) (hvu : v ≤ u) :
    (∀ k : ℤ, hashProb (2 ^ u) (fun α β => Survives (2 ^ u) (2 ^ v) α β k) =
      ((2 : ℝ) ^ v) / (2 : ℝ) ^ u) ∧
    (∀ k₁ k₂ : ℤ, 0 < |k₁ - k₂| → |k₁ - k₂| < 2 ^ v →
      hashProb (2 ^ u) (fun α β => Survives (2 ^ u) (2 ^ v) α β k₁ ∧
          Survives (2 ^ u) (2 ^ v) α β k₂) =
        hashProb (2 ^ u) (fun α β => Survives (2 ^ u) (2 ^ v) α β k₁) *
          hashProb (2 ^ u) (fun α β => Survives (2 ^ u) (2 ^ v) α β k₂)) := by
  classical
  have h1 : ∀ k : ℤ, hashProb (2 ^ u) (fun α β => Survives (2 ^ u) (2 ^ v) α β k) =
      ((2 : ℝ) ^ v) / (2 : ℝ) ^ u := by
    intro k
    unfold hashProb
    rw [card_prod_filter (2 ^ u) (fun α β => Survives (2 ^ u) (2 ^ v) α β k),
      count_single u v hvu k]
    push_cast
    field_simp
  refine ⟨h1, fun k₁ k₂ h0 hq => ?_⟩
  rw [h1, h1]
  unfold hashProb
  rw [card_prod_filter (2 ^ u) (fun α β => Survives (2 ^ u) (2 ^ v) α β k₁ ∧
    Survives (2 ^ u) (2 ^ v) α β k₂), count_pair u v hvu k₁ k₂ h0 hq]
  push_cast
  field_simp
