-- Prove2me | solution 1 for RevShareCoord.Wholesale.alpha_closed_forms
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T21:22:14.639608+00:00
-- url     : https://prove2.me/submissions/30d5f5e6-7dfa-4da9-a137-44671dec6346

import Mathlib
import Definitions.hex_90.hex_a8.Def_RevShareCoord_Wholesale_Model

open RevShareCoord.Wholesale

lemma rsc_tangent_lt (p a q : ℝ) (hp : 1 < p) (ha : 0 < a) (hq : 0 ≤ q) (hne : q ≠ a) :
    a ^ p + p * a ^ (p - 1) * (q - a) < q ^ p := by
  have hs : (-1 : ℝ) ≤ q / a - 1 := by
    have : 0 ≤ q / a := div_nonneg hq ha.le
    linarith
  have hs' : q / a - 1 ≠ 0 := by
    intro h
    apply hne
    have : q / a = 1 := by linarith
    field_simp at this
    linarith
  have key := _root_.one_add_mul_self_lt_rpow_one_add hs hs' hp
  have h1 : (1 : ℝ) + (q / a - 1) = q / a := by ring
  rw [h1, Real.div_rpow hq ha.le] at key
  have hap : 0 < a ^ p := Real.rpow_pos_of_pos ha p
  rw [lt_div_iff₀ hap] at key
  have hsplit : a ^ p = a ^ (p - 1) * a := by
    rw [← Real.rpow_add_one ha.ne']; ring_nf
  have : (1 + p * (q / a - 1)) * a ^ p = a ^ p + p * a ^ (p - 1) * (q - a) := by
    rw [hsplit]; field_simp
  linarith

lemma rsc_deriv (α : ℝ) (hα : 0 < α) (x : ℝ) :
    deriv (alphaRevenue α) x = 1 - x ^ α := by
  have hd : HasDerivAt (fun y : ℝ => y ^ (α + 1)) ((α + 1) * x ^ (α + 1 - 1)) x :=
    Real.hasDerivAt_rpow_const (Or.inr (by linarith))
  have h2 : HasDerivAt (alphaRevenue α) (1 - (α + 1) * x ^ (α + 1 - 1) / (α + 1)) x := by
    unfold alphaRevenue
    exact (hasDerivAt_id x).sub (hd.div_const (α + 1))
  rw [h2.deriv]
  have : α + 1 - 1 = α := by ring
  rw [this]
  field_simp

lemma rsc_pow_succ (α q : ℝ) (hα : 0 < α) (hq : 0 ≤ q) : q * q ^ α = q ^ (α + 1) := by
  rw [Real.rpow_add' hq (by linarith), Real.rpow_one]; ring

lemma rsc_supplier (α c q : ℝ) (hα : 0 < α) (hq : 0 ≤ q) :
    supplierProfit (deriv (alphaRevenue α)) c q = q * (1 - c) - q ^ (α + 1) := by
  unfold supplierProfit inducingPrice
  rw [rsc_deriv α hα, ← rsc_pow_succ α q hα hq]; ring

lemma rsc_chain (α c q : ℝ) :
    chainProfit (alphaRevenue α) c q = q * (1 - c) - q ^ (α + 1) / (α + 1) := by
  unfold chainProfit alphaRevenue; ring

lemma rsc_root (α B : ℝ) (hα : 0 < α) (hB : 0 ≤ B) :
    (B ^ (1 / α)) ^ α = B ∧ (B ^ (1 / α)) ^ (α + 1) = B ^ ((1 + α) / α) := by
  constructor
  · rw [← Real.rpow_mul hB]; field_simp; simp
  · rw [← Real.rpow_mul hB]; congr 1; field_simp; ring

lemma rsc_mem (α B : ℝ) (hα : 0 < α) (hB0 : 0 < B) (hB1 : B ≤ 1) :
    B ^ (1 / α) ∈ Set.Icc (0 : ℝ) 1 ∧ 0 < B ^ (1 / α) :=
  ⟨⟨(Real.rpow_pos_of_pos hB0 _).le, Real.rpow_le_one hB0.le hB1 (by positivity)⟩,
    Real.rpow_pos_of_pos hB0 _⟩

theorem solution (α c : ℝ) (hα : 0 < α) (hc0 : 0 < c) (hc1 : c < 1) :
    (((1 - c) / (1 + α)) ^ (1 / α) ∈ Set.Icc (0 : ℝ) 1 ∧
      IsMaxOn (supplierProfit (deriv (alphaRevenue α)) c) (Set.Icc 0 1)
        (((1 - c) / (1 + α)) ^ (1 / α)) ∧
      ∀ q ∈ Set.Icc (0 : ℝ) 1,
        IsMaxOn (supplierProfit (deriv (alphaRevenue α)) c) (Set.Icc 0 1) q →
          q = ((1 - c) / (1 + α)) ^ (1 / α)) ∧
    ((1 - c) ^ (1 / α) ∈ Set.Icc (0 : ℝ) 1 ∧
      IsMaxOn (chainProfit (alphaRevenue α) c) (Set.Icc 0 1) ((1 - c) ^ (1 / α)) ∧
      ∀ q ∈ Set.Icc (0 : ℝ) 1,
        IsMaxOn (chainProfit (alphaRevenue α) c) (Set.Icc 0 1) q → q = (1 - c) ^ (1 / α)) ∧
    retailerProfit (alphaRevenue α) (deriv (alphaRevenue α)) (((1 - c) / (1 + α)) ^ (1 / α)) =
      α / (1 + α) * ((1 - c) / (1 + α)) ^ ((1 + α) / α) ∧
    supplierProfit (deriv (alphaRevenue α)) c (((1 - c) / (1 + α)) ^ (1 / α)) =
      α * ((1 - c) / (1 + α)) ^ ((1 + α) / α) ∧
    chainProfit (alphaRevenue α) c ((1 - c) ^ (1 / α)) =
      α / (1 + α) * (1 - c) ^ ((1 + α) / α) := by
  set B := (1 - c) / (1 + α) with hBdef
  set a := B ^ (1 / α) with hadef
  set b := (1 - c) ^ (1 / α) with hbdef
  have hB0 : 0 < B := div_pos (by linarith) (by linarith)
  have hB1 : B ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  obtain ⟨haI, ha0⟩ := rsc_mem α B hα hB0 hB1
  obtain ⟨hbI, hb0⟩ := rsc_mem α (1 - c) hα (by linarith) (by linarith)
  obtain ⟨haα, hap⟩ := rsc_root α B hα hB0.le
  obtain ⟨hbα, hbp⟩ := rsc_root α (1 - c) hα (by linarith)
  have hp : (1 : ℝ) < α + 1 := by linarith
  have hsub : α + 1 - 1 = α := by ring
  -- strict inequalities away from the maximizers
  have hs_lt : ∀ q, 0 ≤ q → q ≠ a →
      supplierProfit (deriv (alphaRevenue α)) c q <
        supplierProfit (deriv (alphaRevenue α)) c a := by
    intro q hq hne
    have t := rsc_tangent_lt (α + 1) a q hp ha0 hq hne
    rw [hsub, haα] at t
    rw [rsc_supplier α c q hα hq, rsc_supplier α c a hα ha0.le]
    have : 1 - c = (1 + α) * B := by rw [hBdef]; field_simp
    rw [this]; nlinarith
  have hc_lt : ∀ q, 0 ≤ q → q ≠ b →
      chainProfit (alphaRevenue α) c q < chainProfit (alphaRevenue α) c b := by
    intro q hq hne
    have t := rsc_tangent_lt (α + 1) b q hp hb0 hq hne
    rw [hsub, hbα] at t
    rw [rsc_chain, rsc_chain]
    have hpos : (0 : ℝ) < α + 1 := by linarith
    have k := div_lt_div_of_pos_right t hpos
    have e1 : (b ^ (α + 1) + (α + 1) * (1 - c) * (q - b)) / (α + 1) =
        b ^ (α + 1) / (α + 1) + (1 - c) * (q - b) := by field_simp
    rw [e1] at k
    linarith
  have hs_max : IsMaxOn (supplierProfit (deriv (alphaRevenue α)) c) (Set.Icc 0 1) a := by
    intro q hq
    by_cases h : q = a
    · subst h; exact Set.mem_ofPred.mpr le_rfl
    · exact (hs_lt q hq.1 h).le
  have hc_max : IsMaxOn (chainProfit (alphaRevenue α) c) (Set.Icc 0 1) b := by
    intro q hq
    by_cases h : q = b
    · subst h; exact Set.mem_ofPred.mpr le_rfl
    · exact (hc_lt q hq.1 h).le
  refine ⟨⟨haI, hs_max, ?_⟩, ⟨hbI, hc_max, ?_⟩, ?_, ?_, ?_⟩
  · intro q hq hmax
    by_contra h
    exact absurd (hmax haI) (not_le.mpr (hs_lt q hq.1 h))
  · intro q hq hmax
    by_contra h
    exact absurd (hmax hbI) (not_le.mpr (hc_lt q hq.1 h))
  · have h1 : a * B = B ^ ((1 + α) / α) := by
      rw [← hap, ← rsc_pow_succ α a hα ha0.le, haα]
    unfold retailerProfit inducingPrice
    rw [rsc_deriv α hα]
    unfold alphaRevenue
    rw [hap, ← h1, haα]
    have hpos : (0 : ℝ) < α + 1 := by linarith
    field_simp
    ring
  · have h1 : a * B = B ^ ((1 + α) / α) := by
      rw [← hap, ← rsc_pow_succ α a hα ha0.le, haα]
    have h2 : 1 - c = (1 + α) * B := by rw [hBdef]; field_simp
    rw [rsc_supplier α c a hα ha0.le, hap, ← h1, h2]
    ring
  · have h1 : b * (1 - c) = (1 - c) ^ ((1 + α) / α) := by
      rw [← hbp, ← rsc_pow_succ α b hα hb0.le, hbα]
    rw [rsc_chain, hbp, ← h1]
    have hpos : (0 : ℝ) < α + 1 := by linarith
    field_simp
    ring
