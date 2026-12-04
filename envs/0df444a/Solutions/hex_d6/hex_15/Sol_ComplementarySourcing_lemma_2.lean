-- Prove2me | solution 1 for ComplementarySourcing.lemma_2
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T21:21:52.837646+00:00
-- url     : https://prove2.me/submissions/cdab35e4-3914-4716-bc44-cea2c6e3a124

import Mathlib
import Definitions.hex_51.hex_d5.Def_ComplementarySourcing_IsBestResponse
import Definitions.hex_67.hex_b5.Def_ComplementarySourcing_supplierStageProfit

open ComplementarySourcing

/-- The candidate maximizer `y⋆` satisfies `f x + (x - y⋆)²/2 ≤ f y⋆` for every `x ≥ 0`. -/
theorem cs_lemma2_bound {μ α xm w ε : ℝ} (hμ : 0 < μ) (hα : 0 ≤ α) (hxm : 0 ≤ xm) (hw : 0 ≤ w)
    (ystar : ℝ)
    (hy : ystar = if ε ≤ xm then 0 else min (μ * w * (1 + α * xm)) ((ε - xm) / (1 + α * xm)))
    (x : ℝ) (hx : 0 ≤ x) :
    supplierStageProfit μ α xm w ε x + (x - ystar) ^ 2 / 2 ≤
      supplierStageProfit μ α xm w ε ystar := by
  have hc : 0 < 1 + α * xm := by positivity
  set c := 1 + α * xm with hcdef
  have hlin : ∀ z, xm + z + α * xm * z = xm + c * z := fun z => by rw [hcdef]; ring
  have hμw : 0 ≤ μ * w := mul_nonneg hμ.le hw
  unfold supplierStageProfit demand
  split_ifs at hy with h
  · subst hy
    have h1 : min (xm + x + α * xm * x) ε = ε := by
      rw [hlin]; apply min_eq_right; nlinarith
    have h0 : min (xm + 0 + α * xm * 0) ε = ε := by
      apply min_eq_right; linarith
    rw [h1, h0]; nlinarith
  · rw [not_le] at h
    set k := (ε - xm) / c with hk
    have hkpos : 0 < k := div_pos (by linarith) hc
    have hck : c * k = ε - xm := by rw [hk]; field_simp
    have hmin : ∀ z, min (xm + z + α * xm * z) ε = xm + c * min z k := by
      intro z
      rw [hlin]
      rcases le_total z k with hz | hz
      · rw [min_eq_left hz, min_eq_left]; nlinarith [mul_le_mul_of_nonneg_left hz hc.le]
      · rw [min_eq_right hz, min_eq_right] <;> nlinarith [mul_le_mul_of_nonneg_left hz hc.le]
    rw [hmin, hmin]
    set a := μ * w * c with ha
    have ha0 : 0 ≤ a := by positivity
    have key : ∀ z, w * (μ * (xm + c * min z k)) = μ * w * xm + a * min z k := fun z => by
      rw [ha]; ring
    rw [key, key]
    rcases le_total a k with hak | hak
    · rw [min_eq_left hak] at hy
      subst hy
      rw [min_eq_left hak]
      have : min x k ≤ x := min_le_left _ _
      nlinarith
    · rw [min_eq_right hak] at hy
      subst hy
      rw [min_self]
      rcases le_total x k with hxk | hxk
      · rw [min_eq_left hxk]; nlinarith
      · rw [min_eq_right hxk]; nlinarith

theorem solution {μ α xm w ε y : ℝ} (hμ : 0 < μ) (hα : 0 ≤ α) (hxm : 0 ≤ xm) (hw : 0 ≤ w) :
    ComplementarySourcing.IsBestResponse (Set.Ici 0)
        (ComplementarySourcing.supplierStageProfit μ α xm w ε) y ↔
      (xm ≥ ε → y = 0) ∧
        (xm ≤ ε → y = min (μ * w * (1 + α * xm)) ((ε - xm) / (1 + α * xm))) := by
  set ystar : ℝ :=
    if ε ≤ xm then 0 else min (μ * w * (1 + α * xm)) ((ε - xm) / (1 + α * xm)) with hys
  have hc : 0 < 1 + α * xm := by positivity
  have hy0 : 0 ≤ ystar := by
    rw [hys]; split_ifs with h
    · exact le_rfl
    · rw [not_le] at h
      exact le_min (by positivity) (div_nonneg (by linarith) hc.le)
  have hb := cs_lemma2_bound hμ hα hxm hw ystar hys
  have hiff : IsBestResponse (Set.Ici 0) (supplierStageProfit μ α xm w ε) y ↔ y = ystar := by
    constructor
    · rintro ⟨hyB, hmax⟩
      have h1 := hmax ystar hy0
      have h2 := hb y hyB
      nlinarith [sq_nonneg (y - ystar)]
    · rintro rfl
      refine ⟨hy0, fun z hz => ?_⟩
      have := hb z hz
      nlinarith [sq_nonneg (z - ystar)]
  rw [hiff, hys]
  split_ifs with h
  · constructor
    · rintro rfl
      refine ⟨fun _ => rfl, fun h' => ?_⟩
      have he : ε = xm := le_antisymm h h'
      rw [he, sub_self, zero_div, min_eq_right (by positivity)]
    · rintro ⟨h1, _⟩; exact h1 h
  · rw [not_le] at h
    constructor
    · rintro rfl
      exact ⟨fun h' => absurd h' (not_le.mpr h), fun _ => rfl⟩
    · rintro ⟨_, h2⟩; exact h2 h.le
