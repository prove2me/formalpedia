-- Prove2me | solution 1 for vanishingRatioFromInfiniteReciprocalLIntegralV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-04T07:07:34.633397+00:00
-- url     : https://prove2.me/submissions/fd337f3d-adc8-4392-b200-6bb9183815e7

import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

open Set MeasureTheory
open scoped ENNReal

set_option autoImplicit false

theorem solution
    (rho : Measure ℝ) (F G : ℝ → ℝ≥0∞) (b : ℝ) (hb : 0 < b)
    (hFinite : (∫⁻ t in Ioc 0 b, F t ∂rho) ≠ ⊤)
    (hDivergence : ∀ r : ℝ, 0 < r → (∫⁻ t in Ioc 0 r, (G t)⁻¹ ∂rho) = ⊤)
    (a : ℝ) (ha : 0 < a) (eps : ℝ≥0∞) (heps : eps ≠ 0) :
    ∃ t ∈ Ioc 0 b, t < a ∧ F t * G t < eps := by
  let u := min b (a / 2)
  have hu : 0 < u := lt_min hb (half_pos ha)
  have hub : u ≤ b := min_le_left _ _
  have hua : u < a := (min_le_right _ _).trans_lt (half_lt_self ha)
  let c : ℝ≥0∞ := min eps 1
  have hc : c ≤ eps := min_le_left _ _
  have hc0 : c ≠ 0 := (lt_min (pos_iff_ne_zero.mpr heps) zero_lt_one).ne'
  have hcFin : c ≠ ⊤ := ne_top_of_le_ne_top (by simp : (1 : ℝ≥0∞) ≠ ⊤) (min_le_right _ _)
  by_contra! h
  apply hFinite
  apply top_unique
  calc
    ⊤ = ∫⁻ t in Ioc 0 u, c * (G t)⁻¹ ∂rho := by
      rw [lintegral_const_mul' _ _ hcFin, hDivergence u hu, ENNReal.mul_top hc0]
    _ ≤ ∫⁻ t in Ioc 0 u, F t ∂rho := by
      apply setLIntegral_mono' measurableSet_Ioc
      intro t ht
      have hIn : t ∈ Ioc 0 b := ⟨ht.1, ht.2.trans hub⟩
      calc
        c * (G t)⁻¹ ≤ (F t * G t) * (G t)⁻¹ :=
          mul_le_mul' (hc.trans (h t hIn (ht.2.trans_lt hua))) le_rfl
        _ = F t * (G t * (G t)⁻¹) := mul_assoc _ _ _
        _ ≤ F t * 1 := mul_le_mul' le_rfl (ENNReal.mul_inv_le_one _)
        _ = F t := mul_one _
    _ ≤ ∫⁻ t in Ioc 0 b, F t ∂rho :=
      lintegral_mono_set (fun _ ht => ⟨ht.1, ht.2.trans hub⟩)
