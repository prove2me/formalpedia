-- Prove2me | solution 1 for Mata2024.Bridges.discountedModulus
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T17:24:26.473485+00:00
-- url     : https://prove2.me/submissions/e8f2262b-4422-4ce3-aad9-00e31896023f

import Mathlib
open MeasureTheory Set Filter
open scoped Topology
noncomputable section
set_option autoImplicit false

theorem solution (T B : ℝ) (F G D : ℝ → ℝ)
    (hB : 0 ≤ B)
    (hF : ∀ t ∈ Icc 0 T, |F t| ≤ B)
    (hD : ContinuousOn D (Icc 0 T))
    (hDb : ∀ t ∈ Icc 0 T, D t ∈ Icc 0 1)
    (hMod : ∀ η > 0, ∃ d > 0, ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T,
      s ≤ t → t-s ≤ d → |F t-F s| ≤ η + (G t-G s)) :
    ∀ η > 0, ∃ d > 0, ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T,
      s ≤ t → t-s ≤ d → |D t*F t-D s*F s| ≤ η + (G t-G s) := by
  intro η hη
  obtain ⟨d₁,h₁,hF₁⟩ := hMod (η/2) (half_pos hη)
  have hc : UniformContinuousOn D (Icc 0 T) := isCompact_Icc.uniformContinuousOn_of_continuous hD
  have hc' := Metric.uniformContinuousOn_iff.mp hc (η/(2*(1+B))) (div_pos hη (by positivity))
  obtain ⟨d₂,h₂,hD₂⟩ := hc'
  let d := min d₁ (d₂/2)
  have hd : 0 < d := lt_min h₁ (half_pos h₂)
  refine ⟨d,hd,?_⟩
  intro s hs t ht hst hGap
  have hGap₁ : t-s ≤ d₁ := hGap.trans (min_le_left _ _)
  have hGap₂ : dist t s < d₂ := by
    rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hst)]
    exact (hGap.trans (min_le_right _ _)).trans_lt (by linarith)
  have H := hD₂ t ht s hs hGap₂
  rw [Real.dist_eq] at H
  have hProd : |D t-D s| * |F s| ≤ η/2 := by
    calc
      _ ≤ (η/(2*(1+B)))*B := mul_le_mul H.le (hF s hs) (abs_nonneg _) (by positivity)
      _ ≤ η/2 := by
        have h : (η/(2*(1+B)))*(1+B) = η/2 := by field_simp <;> ring
        nlinarith [show 0 ≤ η/(2*(1+B)) by positivity]
  have E : D t*F t-D s*F s = D t*(F t-F s)+(D t-D s)*F s := by ring
  rw [E]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg (hDb t ht).1]
  have hTerm := mul_le_of_le_one_left (abs_nonneg (F t-F s)) (hDb t ht).2
  linarith [hF₁ s hs t ht hst hGap₁,hTerm,hProd]
