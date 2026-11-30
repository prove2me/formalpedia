-- Prove2me | solution 1 for CEPolytopeHard.interpolant_bounds
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T11:27:15.54874+00:00
-- url     : https://prove2.me/submissions/c19d8671-9ddc-4284-bab0-39f224907c9e

import Mathlib
import Definitions.hex_14.hex_6e.Def_CEPolytopeHard_pm
set_option autoImplicit false
namespace CEPolytopeHard.CIB
open CEPolytopeHard
lemma sum_Icc_shift (m : ℕ) (f : ℕ → ℝ) :
    ∑ j ∈ Finset.Icc 1 m, f j = ∑ i ∈ Finset.range m, f (i + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_range_succ]
lemma zp (j : ℕ) : (4 : ℝ) ^ (-((j : ℕ) : ℤ)) = ((4 : ℝ) ^ j)⁻¹ := by
  rw [zpow_neg, zpow_natCast]
lemma pm_eq (m : ℕ) (x : ℝ) :
    pm m x = x - ∑ i ∈ Finset.range m, ((4 : ℝ) ^ (i + 1))⁻¹ * tent^[i + 1] x := by
  unfold pm
  rw [sum_Icc_shift m (fun j => (4 : ℝ) ^ (-(j : ℤ)) * tent^[j] x)]
  congr 1
lemma pm_succ (m : ℕ) (x : ℝ) :
    pm (m + 1) x = x - tent x / 2 + pm m (tent x) / 4 := by
  rw [pm_eq, pm_eq, Finset.sum_range_succ']
  have : ∀ i ∈ Finset.range m, ((4 : ℝ) ^ (i + 1 + 1))⁻¹ * tent^[i + 1 + 1] x =
      ((4 : ℝ) ^ (i + 1))⁻¹ * tent^[i + 1] (tent x) / 4 := by
    intro i _
    rw [Function.iterate_succ_apply, pow_succ (4 : ℝ) (i + 1)]
    field_simp
  rw [Finset.sum_congr rfl this, ← Finset.sum_div]
  simp only [zero_add, pow_one, Function.iterate_one]
  ring
lemma tent_mem {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) : tent x ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨h0, h1⟩ := hx
  unfold tent
  constructor
  · exact le_min (by linarith) (by linarith)
  · rcases le_total x (1/2) with h | h
    · exact (min_le_left _ _).trans (by linarith)
    · exact (min_le_right _ _).trans (by linarith)
lemma tent_le {x : ℝ} (h : x ≤ 1 / 2) : tent x = 2 * x := by
  unfold tent; exact min_eq_left (by linarith)
lemma tent_ge {x : ℝ} (h : 1 / 2 ≤ x) : tent x = 2 * (1 - x) := by
  unfold tent; exact min_eq_right (by linarith)
lemma two_pow_pos' (m : ℕ) : (0 : ℝ) < 2 ^ m := by positivity
lemma clause2 (m : ℕ) : ∀ j : ℕ, j < 2 ^ m → ∀ x ∈ Set.Icc ((j : ℝ) / 2 ^ m) (((j : ℝ) + 1) / 2 ^ m),
      pm m x - x ^ 2 = (x - (j : ℝ) / 2 ^ m) * (((j : ℝ) + 1) / 2 ^ m - x) := by
  induction m with
  | zero =>
    intro j hj x _
    have : j = 0 := by simpa using hj
    subst this
    simp [pm]; ring
  | succ m ih =>
    intro j hj x hx
    have hP : (0 : ℝ) < 2 ^ m := two_pow_pos' m
    have h2 : (2 : ℝ) ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ]; ring
    rw [h2] at hx ⊢
    obtain ⟨hx1, hx2⟩ := hx
    by_cases hjm : j < 2 ^ m
    · 
      have hjr : (j : ℝ) + 1 ≤ 2 ^ m := by exact_mod_cast hjm
      have hxle : x ≤ 1 / 2 := by
        calc x ≤ ((j : ℝ) + 1) / (2 * 2 ^ m) := hx2
          _ ≤ 2 ^ m / (2 * 2 ^ m) := by gcongr
          _ = 1 / 2 := by field_simp
      rw [pm_succ, tent_le hxle]
      have hmem : 2 * x ∈ Set.Icc ((j : ℝ) / 2 ^ m) (((j : ℝ) + 1) / 2 ^ m) := by
        constructor
        · rw [div_le_iff₀ hP]; rw [div_le_iff₀ (by positivity)] at hx1; linarith
        · rw [le_div_iff₀ hP]; rw [le_div_iff₀ (by positivity)] at hx2; linarith
      have := ih j hjm (2 * x) hmem
      have e : pm m (2 * x) = (2 * x) ^ 2 + (2 * x - (j : ℝ) / 2 ^ m) * (((j : ℝ) + 1) / 2 ^ m - 2 * x) := by
        linarith
      rw [e]; field_simp; ring
    · 
      push_neg at hjm
      have hj2 : j < 2 * 2 ^ m := by rw [pow_succ] at hj; omega
      set j' := 2 * 2 ^ m - 1 - j with hj'
      have hj'lt : j' < 2 ^ m := by omega
      have hjr : (2 ^ m : ℝ) ≤ j := by exact_mod_cast hjm
      have hxge : 1 / 2 ≤ x := by
        calc (1 : ℝ) / 2 = 2 ^ m / (2 * 2 ^ m) := by field_simp
          _ ≤ (j : ℝ) / (2 * 2 ^ m) := by gcongr
          _ ≤ x := hx1
      have hj'r : (j' : ℝ) = 2 * 2 ^ m - 1 - j := by
        rw [hj']; push_cast [Nat.cast_sub (by omega : 1 + j ≤ 2 * 2 ^ m)]
        rw [Nat.sub_sub, Nat.cast_sub (by omega : 1 + j ≤ 2 * 2 ^ m)]; push_cast; ring
      rw [pm_succ, tent_ge hxge]
      have hmem : 2 * (1 - x) ∈ Set.Icc ((j' : ℝ) / 2 ^ m) (((j' : ℝ) + 1) / 2 ^ m) := by
        rw [hj'r]
        constructor
        · rw [div_le_iff₀ hP]; rw [le_div_iff₀ (by positivity)] at hx2; linarith
        · rw [le_div_iff₀ hP]; rw [div_le_iff₀ (by positivity)] at hx1; linarith
      have := ih j' hj'lt _ hmem
      rw [hj'r] at this
      have e : pm m (2 * (1 - x)) = (2 * (1 - x)) ^ 2 + (2 * (1 - x) - (2 * 2 ^ m - 1 - (j : ℝ)) / 2 ^ m) *
          ((2 * 2 ^ m - 1 - (j : ℝ) + 1) / 2 ^ m - 2 * (1 - x)) := by linarith
      rw [e]; field_simp; ring
theorem main (m : ℕ) :
    (∀ j : ℕ, j ≤ 2 ^ m → pm m ((j : ℝ) / 2 ^ m) = ((j : ℝ) / 2 ^ m) ^ 2) ∧
    (∀ j : ℕ, j < 2 ^ m → ∀ x ∈ Set.Icc ((j : ℝ) / 2 ^ m) (((j : ℝ) + 1) / 2 ^ m),
      pm m x - x ^ 2 = (x - (j : ℝ) / 2 ^ m) * (((j : ℝ) + 1) / 2 ^ m - x)) ∧
    ∀ x ∈ Set.Icc (0 : ℝ) 1, x ^ 2 ≤ pm m x ∧ pm m x ≤ x ^ 2 + (4 : ℝ) ^ (-((m : ℤ) + 1)) := by
  have hP : (0 : ℝ) < 2 ^ m := two_pow_pos' m
  refine ⟨?_, clause2 m, ?_⟩
  · intro j hj
    rcases Nat.lt_or_ge j (2 ^ m) with h | h
    · have := clause2 m j h ((j : ℝ) / 2 ^ m)
        ⟨le_refl _, by gcongr; linarith⟩
      rw [sub_self, zero_mul] at this; linarith
    · have hj : j = 2 ^ m := le_antisymm hj h
      subst hj
      have h1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
      have hm1 : ((2 ^ m - 1 : ℕ) : ℝ) = 2 ^ m - 1 := by
        rw [Nat.cast_sub h1]; push_cast; ring
      have hx1 : ((2 ^ m : ℕ) : ℝ) / 2 ^ m = 1 := by push_cast; field_simp
      have := clause2 m (2 ^ m - 1) (by omega) 1 (by
        rw [hm1]; constructor
        · rw [div_le_iff₀ hP]; linarith
        · rw [le_div_iff₀ hP]; linarith)
      rw [hm1, show ((2 : ℝ) ^ m - 1 + 1) / 2 ^ m = 1 by field_simp; ring] at this
      rw [hx1]; simp at this ⊢; linarith
  · intro x hx
    obtain ⟨h0, h1⟩ := hx
    set k := ⌊x * 2 ^ m⌋₊ with hk
    set j := min k (2 ^ m - 1) with hjdef
    have h1' : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    have hj : j < 2 ^ m := by omega
    have hjle : (j : ℝ) ≤ x * 2 ^ m := by
      have : (j : ℝ) ≤ k := by exact_mod_cast min_le_left _ _
      exact this.trans (Nat.floor_le (by positivity))
    have hjge : x * 2 ^ m ≤ (j : ℝ) + 1 := by
      rcases le_total k (2 ^ m - 1) with hh | hh
      · rw [hjdef, min_eq_left hh]; exact (Nat.lt_floor_add_one _).le
      · rw [hjdef, min_eq_right hh]
        push_cast [Nat.cast_sub h1']
        have : x * 2 ^ m ≤ 2 ^ m := by nlinarith
        linarith
    have hmem : x ∈ Set.Icc ((j : ℝ) / 2 ^ m) (((j : ℝ) + 1) / 2 ^ m) :=
      ⟨by rw [div_le_iff₀ hP]; linarith, by rw [le_div_iff₀ hP]; linarith⟩
    have e := clause2 m j hj x hmem
    obtain ⟨ha, hb⟩ := hmem
    have h4 : (4 : ℝ) ^ (-((m : ℤ) + 1)) = (1 / (2 ^ m)) ^ 2 / 4 := by
      rw [zpow_neg, show ((m : ℤ) + 1) = ((m + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]
      field_simp; ring
    rw [h4]
    have hw : ((j : ℝ) + 1) / 2 ^ m - (j : ℝ) / 2 ^ m = 1 / 2 ^ m := by ring
    constructor
    · have : 0 ≤ (x - (j : ℝ) / 2 ^ m) * (((j : ℝ) + 1) / 2 ^ m - x) :=
        mul_nonneg (by linarith) (by linarith)
      linarith
    · have : (x - (j : ℝ) / 2 ^ m) * (((j : ℝ) + 1) / 2 ^ m - x) ≤ (1 / 2 ^ m) ^ 2 / 4 := by
        rw [← hw]; nlinarith [sq_nonneg (x - (j : ℝ) / 2 ^ m - (((j : ℝ) + 1) / 2 ^ m - x))]
      linarith
end CEPolytopeHard.CIB
open CEPolytopeHard in
theorem solution (m : ℕ) :
    (∀ j : ℕ, j ≤ 2 ^ m → pm m ((j : ℝ) / 2 ^ m) = ((j : ℝ) / 2 ^ m) ^ 2) ∧
    (∀ j : ℕ, j < 2 ^ m → ∀ x ∈ Set.Icc ((j : ℝ) / 2 ^ m) (((j : ℝ) + 1) / 2 ^ m),
      pm m x - x ^ 2 = (x - (j : ℝ) / 2 ^ m) * (((j : ℝ) + 1) / 2 ^ m - x)) ∧
    ∀ x ∈ Set.Icc (0 : ℝ) 1, x ^ 2 ≤ pm m x ∧ pm m x ≤ x ^ 2 + (4 : ℝ) ^ (-((m : ℤ) + 1)) :=
  CEPolytopeHard.CIB.main m
