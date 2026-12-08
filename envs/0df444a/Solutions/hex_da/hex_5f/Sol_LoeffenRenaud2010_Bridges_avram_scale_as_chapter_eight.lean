-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.avram_scale_as_chapter_eight
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T07:53:36.335156+00:00
-- url     : https://prove2.me/submissions/2d7c2162-fc18-4207-8c11-daffbdc72eb6

import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Mathlib.Analysis.Convex.Function
import Mathlib.Tactic.Linarith

open MeasureTheory Set AvramDividend.Classical
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (q φ : ℝ) (hq : 0 < q) (hφ : 0 < φ)
    (hr : IsGreatest {r : ℝ | 0 ≤ r ∧ X.ψ r = q} φ)
    (hconv : ConvexOn ℝ (Ici 0) X.ψ) (hψ0 : X.ψ 0 = 0)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W) :
    Kyprianou.Ch08.IsQScale X.ψ q W ∧ Kyprianou.Ch08.Phi X.ψ q = φ := by
  have hPhi : Kyprianou.Ch08.Phi X.ψ q = φ := hr.csSup_eq
  refine ⟨?_,hPhi⟩
  refine ⟨?_,hW.1,?_,hW.2.2.1,hW.2.2.2.1,?_⟩
  · rw [Kyprianou.Ch08.PhiIsLargestRoot, hPhi]
    exact ⟨hq.le,hr.1,hr.2⟩
  · intro y
    by_cases h : 0 ≤ y
    · exact hW.2.1 y h
    · rw [hW.1 y (lt_of_not_ge h)]
  · intro β hβ hβφ
    rw [hPhi] at hβφ
    have hβp : 0 < β := hφ.trans hβφ
    let a : ℝ := φ / β
    have ha : 0 ≤ a := div_nonneg hφ.le hβ
    have ha1 : a < 1 := (div_lt_one hβp).2 hβφ
    have hsum : (1-a)+a=1 := sub_add_cancel _ _
    have hb : (1-a) • (0 : ℝ) + a • β = φ := by
      simp only [smul_eq_mul,mul_zero,zero_add,a]
      exact div_mul_cancel₀ _ hβp.ne'
    have H := hconv.2 (show (0 : ℝ) ∈ Ici 0 from mem_Ici.mpr le_rfl) (mem_Ici.mpr hβ)
      (sub_nonneg.mpr ha1.le) ha hsum
    rw [hb,hψ0] at H
    change X.ψ φ ≤ (1-a)*0 + a * X.ψ β at H
    rw [hr.1.2,mul_zero,zero_add] at H
    have hgt : q < X.ψ β := by
      by_contra! hle
      exact (not_lt_of_ge H) ((mul_le_mul_of_nonneg_left hle ha).trans_lt
        (by simpa using mul_lt_mul_of_pos_right ha1 hq))
    simpa only [neg_mul] using hW.2.2.2.2 β hβ hgt
