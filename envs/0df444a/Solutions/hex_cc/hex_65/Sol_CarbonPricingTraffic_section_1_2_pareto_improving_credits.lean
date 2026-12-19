-- Prove2me | solution 1 for CarbonPricingTraffic.section_1_2_pareto_improving_credits
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T18:27:02.253402+00:00
-- url     : https://prove2.me/submissions/7e10cf5a-694a-4489-a7f9-b485c419b443

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_af.hex_9a.Thm_CarbonPricingTraffic_section_7_revenue_recycling

open CarbonPricingTraffic in
theorem solution (N : Inst) (τ : N.Flow → N.Flow) (g0 : N.Path → ℝ)
    (p B : ℝ) (x x₀ : N.Flow) (hx : x ∈ N.WE1 τ g0 p) (h₀ : x₀ ∈ N.WE1 τ g0 0)
    (hB : N.G1 g0 x = B) :
    let π : ℝ → N.Flow → N.I → ℝ := fun l y i =>
      Finset.univ.inf' Finset.univ_nonempty (fun q : N.P i => τ y ⟨i, q⟩ + l * g0 ⟨i, q⟩)
    let T : N.Flow → ℝ := fun y => ∑ ip, τ y ip * y ip
    (∀ κ : N.I → ℝ, ∑ i, N.d i * κ i = B →
      ∑ i, N.d i * (π p x i - p * κ i - π 0 x₀ i) = T x - T x₀) ∧
    (0 < p → ((∃ κ : N.I → ℝ, ∑ i, N.d i * κ i = B ∧ ∀ i, π p x i - p * κ i ≤ π 0 x₀ i) ↔
      T x ≤ T x₀)) ∧
    (0 < p → T x ≤ T x₀ → ∃ κ : N.I → ℝ, ∑ i, N.d i * κ i = B ∧
      (∀ i, π p x i - p * κ i ≤ π 0 x₀ i) ∧ ∀ i, (π p x i - π 0 x₀ i) / p ≤ κ i) := by
  intro π T
  have hid : ∀ (l : ℝ) (y : N.Flow), y ∈ N.WE1 τ g0 l →
      ∑ i, N.d i * π l y i = T y + l * N.G1 g0 y := by
    intro l y hy
    obtain ⟨h1, -, -⟩ := section_7_revenue_recycling N τ g0 l y hy
    have hi : ∀ i, N.d i * π l y i =
        ∑ q : N.P i, τ y ⟨i, q⟩ * y ⟨i, q⟩ + l * ∑ q : N.P i, g0 ⟨i, q⟩ * y ⟨i, q⟩ := by
      intro i
      have e1 := h1 i
      simp only at e1
      simp only [π]
      rw [e1]
      have hd := (N.d_pos i).ne'
      field_simp
    simp only [T, Inst.G1]
    rw [Finset.sum_congr rfl fun i _ => hi i, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Fintype.sum_sigma (fun ip : N.Path => τ y ip * y ip),
      ← Fintype.sum_sigma (fun ip : N.Path => g0 ip * y ip)]
  have Hx := hid p x hx
  have H0 := hid 0 x₀ h₀
  rw [zero_mul, add_zero] at H0
  rw [hB] at Hx
  have part1 : ∀ κ : N.I → ℝ, ∑ i, N.d i * κ i = B →
      ∑ i, N.d i * (π p x i - p * κ i - π 0 x₀ i) = T x - T x₀ := by
    intro κ hκ
    have e : ∑ i, N.d i * (π p x i - p * κ i - π 0 x₀ i) =
        ∑ i, N.d i * π p x i - p * ∑ i, N.d i * κ i - ∑ i, N.d i * π 0 x₀ i := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [e, hκ, Hx, H0]; ring
  -- construction of an allocation
  have constr : 0 < p → T x ≤ T x₀ → ∃ κ : N.I → ℝ, ∑ i, N.d i * κ i = B ∧
      (∀ i, π p x i - p * κ i ≤ π 0 x₀ i) ∧ ∀ i, (π p x i - π 0 x₀ i) / p ≤ κ i := by
    intro hp hT
    rcases isEmpty_or_nonempty N.I with hI | hI
    · refine ⟨fun _ => 0, ?_, fun i => (IsEmpty.false i).elim, fun i => (IsEmpty.false i).elim⟩
      have hG : N.G1 g0 x = 0 := by
        simp only [Inst.G1]
        rw [Fintype.sum_sigma]
        simp
      simp only [Finset.univ_eq_empty, Finset.sum_empty]
      linarith
    · set D := ∑ i, N.d i
      have hD : 0 < D := Finset.sum_pos (fun i _ => N.d_pos i) Finset.univ_nonempty
      set Δ := ∑ i, N.d i * (π p x i - π 0 x₀ i)
      have hΔ : Δ = T x - T x₀ + p * B := by
        have e : Δ = ∑ i, N.d i * π p x i - ∑ i, N.d i * π 0 x₀ i := by
          simp only [Δ]; rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun i _ => by ring
        rw [e, Hx, H0]; ring
      set s := (B - Δ / p) / D
      have hs : 0 ≤ s := by
        apply div_nonneg _ hD.le
        rw [sub_nonneg, div_le_iff₀ hp, hΔ]; linarith
      refine ⟨fun i => (π p x i - π 0 x₀ i) / p + s, ?_, fun i => ?_, fun i => ?_⟩
      · have e : ∑ i, N.d i * ((π p x i - π 0 x₀ i) / p + s) = Δ / p + s * D := by
          simp only [Δ, D]
          rw [Finset.sum_div, Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ => by ring
        rw [e]; simp only [s]; field_simp; ring
      · have : p * ((π p x i - π 0 x₀ i) / p + s) = (π p x i - π 0 x₀ i) + p * s := by
          field_simp
        rw [this]; nlinarith
      · linarith
  refine ⟨part1, fun hp => ⟨fun ⟨κ, hκ, hle⟩ => ?_, fun hT => ?_⟩, constr⟩
  · have h := part1 κ hκ
    have : ∑ i, N.d i * (π p x i - p * κ i - π 0 x₀ i) ≤ 0 :=
      Finset.sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos (N.d_pos i).le
        (by linarith [hle i])
    linarith
  · obtain ⟨κ, h1, h2, -⟩ := constr hp hT
    exact ⟨κ, h1, h2⟩
