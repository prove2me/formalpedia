-- Prove2me | solution 1 for Kyprianou.Ch05.pureJumpClockFactorV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T18:26:52.301691+00:00
-- url     : https://prove2.me/submissions/889fe2a9-79d0-4ef7-acd2-cd32e2279556

import Mathlib
import Theorems.hex_74.hex_60.Thm_FamousTheorems_mcshane_lipschitz_extension
open MeasureTheory ProbabilityTheory Filter Set Function Topology
open scoped NNReal ENNReal BigOperators
set_option autoImplicit false

/-- Lipschitz factorisation through an increasing variation clock. -/
theorem solution
    (f V : ℝ≥0 → ℝ) (T : ℝ≥0)
    (h : ∀ u ∈ Icc 0 T, ∀ v ∈ Icc 0 T,
      |f u - f v| ≤ |V u - V v|) :
    ∃ g : ℝ → ℝ, LipschitzWith 1 g ∧
      ∀ t ∈ Icc 0 T, g (V t) = f t := by
  classical
  let S := V '' Icc 0 T
  have hex (x : ℝ) (hx : x ∈ S) : ∃ t ∈ Icc 0 T, V t = x := hx
  let g₀ (x : ℝ) : ℝ := if hx : x ∈ S then f (Classical.choose (hex x hx)) else 0
  have hval (t : ℝ≥0) (ht : t ∈ Icc 0 T) : g₀ (V t) = f t := by
    have hx : V t ∈ S := ⟨t, ht, rfl⟩
    simp only [g₀, dif_pos hx]
    have hh := Classical.choose_spec (hex (V t) hx)
    have hb := h _ hh.1 t ht
    rw [hh.2, sub_self, abs_zero] at hb
    exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hb (abs_nonneg _)))
  have hL : LipschitzOnWith 1 g₀ S := by
    apply LipschitzOnWith.of_dist_le_mul
    rintro x ⟨u, hu, rfl⟩ y ⟨v, hv, rfl⟩
    simpa [hval u hu, hval v hv, Real.dist_eq] using h u hu v hv
  obtain ⟨g, hg, heq⟩ := FamousTheorems.mcshane_lipschitz_extension hL
  refine ⟨g, hg, fun t ht => ?_⟩
  have hx : V t ∈ S := ⟨t, ht, rfl⟩
  exact (heq hx).symm.trans (hval t ht)

