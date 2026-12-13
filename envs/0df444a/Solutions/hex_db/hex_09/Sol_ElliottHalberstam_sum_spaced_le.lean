-- Prove2me | solution 1 for ElliottHalberstam.sum_spaced_le
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:09:41.991852+00:00
-- url     : https://prove2.me/submissions/c6df99e1-66ac-4c25-b3b5-e8981f2aa383

import Mathlib
import Definitions.hex_20.hex_86.Def_EH_LargeSieve

section
open Finset

namespace ElliottHalberstam

theorem distInt_nonneg (x : ℝ) : 0 ≤ distInt x := abs_nonneg _

theorem distInt_le_half (x : ℝ) : distInt x ≤ 1 / 2 := abs_sub_round x

theorem distInt_le_abs_sub_intCast (x : ℝ) (z : ℤ) : distInt x ≤ |x - z| := round_le x z

theorem sum_inv_sq_le_two (J : ℕ) : ∑ j ∈ Icc 1 J, (1 : ℝ) / (j : ℝ) ^ 2 ≤ 2 := by
  rcases Nat.eq_zero_or_pos J with rfl | hJ
  · simp
  have key : ∀ J : ℕ, 1 ≤ J → ∑ j ∈ Icc 1 J, (1 : ℝ) / (j : ℝ) ^ 2 ≤ 2 - 1 / J := by
    intro J hJ
    induction J, hJ using Nat.le_induction with
    | base => norm_num
    | succ J hJ ih =>
      rw [sum_Icc_succ_top (by omega)]
      have hJ0 : (0 : ℝ) < J := by exact_mod_cast hJ
      have h1 : (1 : ℝ) / ((J + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / J - 1 / ((J + 1 : ℕ) : ℝ) := by
        push_cast
        rw [div_sub_div _ _ hJ0.ne' (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      linarith
  have := key J hJ
  have : (0 : ℝ) ≤ 1 / J := by positivity
  linarith

variable {ι : Type*}

variable [DecidableEq ι]

end ElliottHalberstam
end

open Finset
open ElliottHalberstam
theorem solution {ι : Type*} [DecidableEq ι] (α : ι → ℝ) (s : Finset ι) {δ : ℝ}
    (hδ : 0 < δ) (hsep : ∀ r ∈ s, ∀ r' ∈ s, r ≠ r' → δ ≤ distInt (α r - α r')) (r : ι)
    (hr : r ∈ s) :
    ∑ r' ∈ s.erase r, 1 / (4 * distInt (α r' - α r) ^ 2) ≤ 1 / δ ^ 2 := by
  set t : ι → ℝ := fun r' ↦ (α r' - α r) - round (α r' - α r) with ht
  set j : ι → ℕ := fun r' ↦ ⌊distInt (α r' - α r) / δ⌋₊ with hj
  set J : ℕ := ⌊1 / δ⌋₊ with hJ
  have hd : ∀ r' ∈ s.erase r, δ ≤ distInt (α r' - α r) := fun r' hr' ↦
    hsep r' (mem_of_mem_erase hr') r hr (ne_of_mem_erase hr')
  have hj1 : ∀ r' ∈ s.erase r, 1 ≤ j r' := fun r' hr' ↦
    Nat.le_floor (by rw [Nat.cast_one, le_div_iff₀ hδ]; linarith [hd r' hr'])
  have hjle : ∀ r', (j r' : ℝ) * δ ≤ distInt (α r' - α r) := fun r' ↦ by
    have := Nat.floor_le (div_nonneg (distInt_nonneg (α r' - α r)) hδ.le)
    rwa [le_div_iff₀ hδ] at this
  have hjlt : ∀ r', distInt (α r' - α r) < ((j r' : ℝ) + 1) * δ := fun r' ↦ by
    have := Nat.lt_floor_add_one (distInt (α r' - α r) / δ)
    rwa [div_lt_iff₀ hδ] at this
  have hjJ : ∀ r', j r' ≤ J := fun r' ↦ Nat.floor_le_floor (by
    rw [div_le_div_iff_of_pos_right hδ]; linarith [distInt_le_half (α r' - α r)])
  set φ : ι → ℕ × Bool := fun r' ↦ (j r', decide (0 ≤ t r')) with hφ
  have hinj : Set.InjOn φ (s.erase r : Finset ι) := by
    intro r' hr' r'' hr'' h
    rw [mem_coe] at hr' hr''
    simp only [hφ, Prod.mk.injEq, decide_eq_decide] at h
    obtain ⟨hjj, hsign⟩ := h
    by_contra hne
    have h1 := hsep r' (mem_of_mem_erase hr') r'' (mem_of_mem_erase hr'') hne
    have h2 := distInt_le_abs_sub_intCast (α r' - α r'')
      (round (α r' - α r) - round (α r'' - α r))
    have e : α r' - α r'' - ((round (α r' - α r) - round (α r'' - α r) : ℤ) : ℝ) =
        t r' - t r'' := by simp only [ht]; push_cast; ring
    rw [e] at h2
    have a1 := hjle r'
    have a2 := hjlt r'
    have b1 := hjle r''
    have b2 := hjlt r''
    have hjj' : (j r' : ℝ) = j r'' := by exact_mod_cast hjj
    rw [hjj'] at a1 a2
    have d1 : distInt (α r' - α r) = |t r'| := rfl
    have d2 : distInt (α r'' - α r) = |t r''| := rfl
    rw [d1] at a1 a2
    rw [d2] at b1 b2
    have hlt : |t r' - t r''| < δ := by
      by_cases hs : 0 ≤ t r'
      · have hs' := hsign.1 hs
        rw [abs_of_nonneg hs] at a1 a2
        rw [abs_of_nonneg hs'] at b1 b2
        rw [abs_sub_lt_iff]; constructor <;> linarith
      · have hs' : ¬ 0 ≤ t r'' := fun h ↦ hs (hsign.2 h)
        rw [abs_of_neg (not_le.1 hs)] at a1 a2
        rw [abs_of_neg (not_le.1 hs')] at b1 b2
        rw [abs_sub_lt_iff]; constructor <;> linarith
    linarith
  calc ∑ r' ∈ s.erase r, 1 / (4 * distInt (α r' - α r) ^ 2)
      ≤ ∑ r' ∈ s.erase r, 1 / (4 * ((j r' : ℝ) * δ) ^ 2) := by
        refine sum_le_sum fun r' hr' ↦ ?_
        have hj1' : (1 : ℝ) ≤ j r' := by exact_mod_cast hj1 r' hr'
        have hpos : 0 < (j r' : ℝ) * δ := by positivity
        have := hjle r'
        exact one_div_le_one_div_of_le (by positivity) (by gcongr)
    _ = ∑ p ∈ (s.erase r).image φ, 1 / (4 * ((p.1 : ℝ) * δ) ^ 2) :=
        (sum_image (f := fun p : ℕ × Bool ↦ 1 / (4 * ((p.1 : ℝ) * δ) ^ 2)) hinj).symm
    _ ≤ ∑ p ∈ Icc 1 J ×ˢ (univ : Finset Bool), 1 / (4 * ((p.1 : ℝ) * δ) ^ 2) := by
        refine sum_le_sum_of_subset_of_nonneg (fun p hp ↦ ?_) fun _ _ _ ↦ by positivity
        obtain ⟨r', hr', rfl⟩ := mem_image.1 hp
        exact mem_product.2 ⟨mem_Icc.2 ⟨hj1 r' hr', hjJ r'⟩, mem_univ _⟩
    _ = 1 / (2 * δ ^ 2) * ∑ j ∈ Icc 1 J, (1 : ℝ) / (j : ℝ) ^ 2 := by
        rw [sum_product, mul_sum]
        refine sum_congr rfl fun j hj ↦ ?_
        have hj0 : (0 : ℝ) < j := by exact_mod_cast (mem_Icc.1 hj).1
        simp only [sum_const, card_univ, Fintype.card_bool, nsmul_eq_mul]
        field_simp
        ring
    _ ≤ 1 / (2 * δ ^ 2) * 2 := mul_le_mul_of_nonneg_left (sum_inv_sq_le_two J) (by positivity)
    _ = 1 / δ ^ 2 := by field_simp
