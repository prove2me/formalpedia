-- Prove2me | solution 1 for KWPurify.Rate.eq_14_multiplicities
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-03T11:52:04.63499+00:00
-- url     : https://prove2.me/submissions/39e846d2-602b-4e85-96ce-a49872a666ef

import Mathlib
import Definitions.hex_fc.hex_7b.Def_KWPurify_Rate_Blocks

/-!
Write a_k = sinh((N−2k+1)β), C_k = C(N,k), m_k = spinMult N k = C_k − C_{k−1} for 1 ≤ k ≤ N/2.
Abel summation by induction on h (2h ≤ N):
  Σ_{k≤h} a_k m_k = C_h a_h + 2 sinh β Σ_{k<h} C_k cosh((N−2k)β),
since a_h − a_{h+1} = 2 sinh β cosh((N−2h)β).
(2cosh β)^N = Σ_{k≤N} C_k cosh((N−2k)β) by add_pow twice; the summand is symmetric under
k ↦ N − k, so the upper half folds onto the lower half. Split on the parity of N.
Weights: divide by sinh β (2cosh β)^N > 0; every term is ≥ 0, so each is ≤ the sum.
-/

open KWPurify.Rate

lemma kw_cosh_pow (β : ℝ) (N : ℕ) :
    (2 * Real.cosh β) ^ N =
      ∑ k ∈ Finset.range (N + 1), (N.choose k : ℝ) * Real.cosh (((N : ℝ) - 2 * k) * β) := by
  have h1 : (2 * Real.cosh β) ^ N = (Real.exp (-β) + Real.exp β) ^ N := by
    rw [Real.cosh_eq]; ring_nf
  have h2 : (2 * Real.cosh β) ^ N = (Real.exp β + Real.exp (-β)) ^ N := by
    rw [Real.cosh_eq]; ring_nf
  have e1 : (2 * Real.cosh β) ^ N = ∑ k ∈ Finset.range (N + 1),
      (N.choose k : ℝ) * Real.exp (((N : ℝ) - 2 * k) * β) := by
    rw [h1, add_pow]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k ≤ N := by simp at hk; omega
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, Nat.cast_sub hk']
    rw [mul_comm]; congr 2; ring
  have e2 : (2 * Real.cosh β) ^ N = ∑ k ∈ Finset.range (N + 1),
      (N.choose k : ℝ) * Real.exp (-(((N : ℝ) - 2 * k) * β)) := by
    rw [h2, add_pow]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k ≤ N := by simp at hk; omega
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, Nat.cast_sub hk']
    rw [mul_comm]; congr 2; ring
  have : ∑ k ∈ Finset.range (N + 1), (N.choose k : ℝ) * Real.cosh (((N : ℝ) - 2 * k) * β) =
      ((2 * Real.cosh β) ^ N + (2 * Real.cosh β) ^ N) / 2 := by
    nth_rw 1 [e1]; rw [e2]
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Real.cosh_eq]; ring
  rw [this]; ring

lemma kw_fold (β : ℝ) (N h : ℕ) (hh : h ≤ N) :
    ∑ k ∈ Finset.range (N + 1), (N.choose k : ℝ) * Real.cosh (((N : ℝ) - 2 * k) * β) =
      ∑ k ∈ Finset.range (h + 1), (N.choose k : ℝ) * Real.cosh (((N : ℝ) - 2 * k) * β) +
      ∑ k ∈ Finset.range (N - h), (N.choose k : ℝ) * Real.cosh (((N : ℝ) - 2 * k) * β) := by
  set f : ℕ → ℝ := fun k => (N.choose k : ℝ) * Real.cosh (((N : ℝ) - 2 * k) * β) with hf
  rw [← Finset.sum_range_add_sum_Ico f (show h + 1 ≤ N + 1 by omega)]
  congr 1
  have hsym : ∀ j ∈ Finset.Ico (h + 1) (N + 1), f j = f (N - j) := by
    intro j hj
    simp only [Finset.mem_Ico] at hj
    simp only [hf]
    rw [Nat.choose_symm (by omega), Nat.cast_sub (by omega), ← Real.cosh_neg]
    congr 2; ring
  rw [Finset.sum_congr rfl hsym, Finset.sum_Ico_reflect f (h + 1) (le_refl (N + 1)),
    Finset.range_eq_Ico, show N + 1 - (N + 1) = 0 by omega, show N + 1 - (h + 1) = N - h by omega]

lemma kw_mult_succ (N k : ℕ) (hk : 2 * (k + 1) ≤ N) :
    spinMult N (k + 1) = (N.choose (k + 1) : ℝ) - N.choose k := by
  unfold spinMult
  have h := Nat.choose_succ_right_eq N k
  have h' : ((N.choose (k + 1) : ℕ) : ℝ) * ((k : ℝ) + 1) = (N.choose k : ℝ) * ((N : ℝ) - k) := by
    have := congrArg (fun n : ℕ => (n : ℝ)) h
    push_cast [Nat.cast_sub (show k ≤ N by omega)] at this
    exact this
  rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
  have hpos : (0 : ℝ) < (N : ℝ) - k := by
    have : (k : ℝ) + 2 ≤ N := by exact_mod_cast (show k + 2 ≤ N by omega)
    linarith
  push_cast
  have hne : (N : ℝ) - (k + 1 : ℝ) + 1 ≠ 0 := by linarith
  field_simp
  have : (N.choose k : ℝ) = (N.choose (k + 1) : ℝ) * ((k : ℝ) + 1) / ((N : ℝ) - k) := by
    rw [h']; field_simp
  rw [this]
  field_simp
  ring

lemma kw_mult_zero (N : ℕ) : spinMult N 0 = 1 := by
  unfold spinMult
  simp only [mul_zero, Nat.sub_zero, Nat.cast_zero, Nat.choose_zero_right, Nat.cast_one,
    mul_one]
  have : (N : ℝ) + 1 ≠ 0 := by positivity
  field_simp

lemma kw_abel (β : ℝ) (N : ℕ) : ∀ h : ℕ, 2 * h ≤ N →
    ∑ k ∈ Finset.range (h + 1), Real.sinh (((N : ℝ) - 2 * k + 1) * β) * spinMult N k =
      (N.choose h : ℝ) * Real.sinh (((N : ℝ) - 2 * h + 1) * β) +
      2 * Real.sinh β * ∑ k ∈ Finset.range h,
        (N.choose k : ℝ) * Real.cosh (((N : ℝ) - 2 * k) * β) := by
  intro h
  induction h with
  | zero => intro _; simp [kw_mult_zero]
  | succ h ih =>
    intro hh
    rw [Finset.sum_range_succ, ih (by omega), kw_mult_succ N h hh, Finset.sum_range_succ]
    have key : Real.sinh (((N : ℝ) - 2 * h + 1) * β) =
        Real.sinh (((N : ℝ) - 2 * (h + 1 : ℕ) + 1) * β) +
          2 * Real.sinh β * Real.cosh (((N : ℝ) - 2 * h) * β) := by
      have e1 : ((N : ℝ) - 2 * h + 1) * β = ((N : ℝ) - 2 * h) * β + β := by ring
      have e2 : ((N : ℝ) - 2 * (h + 1 : ℕ) + 1) * β = ((N : ℝ) - 2 * h) * β - β := by
        push_cast; ring
      rw [e1, e2, Real.sinh_add, Real.sinh_sub]; ring
    rw [key]; ring

lemma kw_identity (N : ℕ) (β : ℝ) : Real.sinh β * (2 * Real.cosh β) ^ N =
    ∑ k ∈ Finset.range (N / 2 + 1),
      Real.sinh (((N - 2 * k : ℕ) + 1 : ℝ) * β) * spinMult N k := by
  have hc : ∀ k ∈ Finset.range (N / 2 + 1),
      Real.sinh (((N - 2 * k : ℕ) + 1 : ℝ) * β) * spinMult N k =
      Real.sinh (((N : ℝ) - 2 * k + 1) * β) * spinMult N k := by
    intro k hk
    simp only [Finset.mem_range] at hk
    rw [Nat.cast_sub (by omega)]; push_cast; ring_nf
  rw [Finset.sum_congr rfl hc, kw_abel β N (N / 2) (by omega), kw_cosh_pow,
    kw_fold β N (N / 2) (by omega)]
  obtain ⟨h, rfl | rfl⟩ := Nat.even_or_odd' N
  · have h2 : 2 * h / 2 = h := by omega
    have h3 : 2 * h - h = h := by omega
    rw [h2, h3, Finset.sum_range_succ]
    have : ((2 * h : ℕ) : ℝ) - 2 * h + 1 = 1 := by push_cast; ring
    have h0 : ((2 * h : ℕ) : ℝ) - 2 * h = 0 := by push_cast; ring
    rw [this, h0]; simp; ring
  · have h2 : (2 * h + 1) / 2 = h := by omega
    have h3 : 2 * h + 1 - h = h + 1 := by omega
    rw [h2, h3, Finset.sum_range_succ]
    have : ((2 * h + 1 : ℕ) : ℝ) - 2 * h + 1 = 2 := by push_cast; ring
    have h0 : ((2 * h + 1 : ℕ) : ℝ) - 2 * h = 1 := by push_cast; ring
    rw [this, h0, show (2 : ℝ) * β = β + β by ring, Real.sinh_add]; simp; ring

theorem solution (N : ℕ) :
    (∀ β : ℝ, Real.sinh β * (2 * Real.cosh β) ^ N =
      ∑ k ∈ Finset.range (N / 2 + 1),
        Real.sinh (((N - 2 * k : ℕ) + 1 : ℝ) * β) * spinMult N k) ∧
    (∀ β : ℝ, 0 < β →
      (∀ k ∈ Finset.range (N / 2 + 1), 0 ≤ spinWeight β N k ∧ spinWeight β N k ≤ 1) ∧
      ∑ k ∈ Finset.range (N / 2 + 1), spinWeight β N k = 1) := by
  refine ⟨fun β => kw_identity N β, fun β hβ => ?_⟩
  have hD : 0 < Real.sinh β * (2 * Real.cosh β) ^ N := by
    have := Real.sinh_pos_iff.mpr hβ
    have := Real.cosh_pos β
    positivity
  have hnn : ∀ k ∈ Finset.range (N / 2 + 1), 0 ≤ spinWeight β N k := by
    intro k hk
    unfold spinWeight spinMult
    have : 0 < Real.sinh (((N - 2 * k : ℕ) + 1 : ℝ) * β) :=
      Real.sinh_pos_iff.mpr (by positivity)
    positivity
  have hsum : ∑ k ∈ Finset.range (N / 2 + 1), spinWeight β N k = 1 := by
    unfold spinWeight
    simp_rw [div_mul_eq_mul_div]
    rw [← Finset.sum_div, ← kw_identity N β, div_self hD.ne']
  refine ⟨fun k hk => ⟨hnn k hk, ?_⟩, hsum⟩
  rw [← hsum]
  exact Finset.single_le_sum hnn hk
