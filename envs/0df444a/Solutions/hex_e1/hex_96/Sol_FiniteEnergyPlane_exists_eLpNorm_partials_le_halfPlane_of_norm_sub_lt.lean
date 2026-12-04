-- Prove2me | solution 1 for FiniteEnergyPlane.exists_eLpNorm_partials_le_halfPlane_of_norm_sub_lt
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-03T11:29:15.686211+00:00
-- url     : https://prove2.me/submissions/4862a745-8cf6-4fab-8180-8e5d3633484d

import Definitions.hex_15.hex_9a.Def_JHolomorphic_Setting
import Theorems.hex_57.hex_ec.Thm_JHolomorphic_eLpNorm_partials_le_halfPlane_of_hasCompactSupport
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Topology.Compactness.Compact



namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff ENNReal NNReal

theorem exists_eLpNorm_partials_le_halfPlane_of_norm_sub_lt_aux {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (p : ℝ) (hp : 1 < p)
    (L : Submodule ℝ E) (A : E →L[ℝ] E) (hA : A.comp A = -ContinuousLinearMap.id ℝ E)
    (hL : IsCompl L (L.map (A : E →ₗ[ℝ] E))) :
    ∃ δ > 0, ∃ C : ℝ, ∀ B : E →L[ℝ] E, ‖B - A‖ < δ →
      ∀ ξ : ℂ → E, HasCompactSupport ξ → ContinuousOn ξ {z : ℂ | 0 ≤ z.im} →
      ContDiffOn ℝ 1 ξ {z : ℂ | 0 < z.im} → (∀ x : ℝ, ξ x ∈ L) →
      MemLp (fun z => fderiv ℝ ξ z 1) (ENNReal.ofReal p) (volume.restrict {z : ℂ | 0 < z.im}) →
      MemLp (fun z => fderiv ℝ ξ z Complex.I) (ENNReal.ofReal p)
        (volume.restrict {z : ℂ | 0 < z.im}) →
      eLpNorm (fun z => fderiv ℝ ξ z 1) (ENNReal.ofReal p) (volume.restrict {z : ℂ | 0 < z.im}) +
          eLpNorm (fun z => fderiv ℝ ξ z Complex.I) (ENNReal.ofReal p)
            (volume.restrict {z : ℂ | 0 < z.im}) ≤
        ENNReal.ofReal C * eLpNorm (fun z => fderiv ℝ ξ z 1 + B (fderiv ℝ ξ z Complex.I))
          (ENNReal.ofReal p) (volume.restrict {z : ℂ | 0 < z.im}) := by
  obtain ⟨C0, hC0⟩ := JHolomorphic.eLpNorm_partials_le_halfPlane_of_hasCompactSupport p hp A hA L hL
  set C := max C0 1 with hCdef
  have hC1 : 1 ≤ C := le_max_right _ _
  have hC : 0 < C := by linarith
  refine ⟨1 / (2 * C), by positivity, 2 * C, fun B hB ξ h1 h2 h3 h4 h5 h6 => ?_⟩
  have hq1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp.le
  set q := ENNReal.ofReal p with hqdef
  set μ := volume.restrict {z : ℂ | 0 < z.im} with hμ
  have hs := h5.aestronglyMeasurable
  have ht := h6.aestronglyMeasurable
  set Xs := eLpNorm (fun z => fderiv ℝ ξ z 1) q μ with hXs
  set Xt := eLpNorm (fun z => fderiv ℝ ξ z Complex.I) q μ with hXt
  set YB := eLpNorm (fun z => fderiv ℝ ξ z 1 + B (fderiv ℝ ξ z Complex.I)) q μ with hYB
  have hXs_top : Xs ≠ ⊤ := h5.eLpNorm_lt_top.ne
  have hXt_top : Xt ≠ ⊤ := h6.eLpNorm_lt_top.ne
  have hYA : eLpNorm (fun z => fderiv ℝ ξ z 1 + A (fderiv ℝ ξ z Complex.I)) q μ ≤
      YB + ENNReal.ofReal (1 / (2 * C)) * (Xs + Xt) := by
    have hsplit : (fun z => fderiv ℝ ξ z 1 + A (fderiv ℝ ξ z Complex.I)) =
        (fun z => fderiv ℝ ξ z 1 + B (fderiv ℝ ξ z Complex.I)) +
          fun z => (A - B) (fderiv ℝ ξ z Complex.I) := by
      funext z; simp
    rw [hsplit]
    refine (eLpNorm_add_le (hs.add (B.continuous.comp_aestronglyMeasurable ht))
      ((A - B).continuous.comp_aestronglyMeasurable ht) hq1).trans ?_
    refine add_le_add le_rfl ?_
    calc eLpNorm (fun z => (A - B) (fderiv ℝ ξ z Complex.I)) q μ
        ≤ ENNReal.ofReal ‖A - B‖ * Xt :=
          eLpNorm_le_mul_eLpNorm_of_ae_le_mul
            (Eventually.of_forall fun z => (A - B).le_opNorm _) q
      _ ≤ ENNReal.ofReal (1 / (2 * C)) * (Xs + Xt) := by
          gcongr
          · rw [← norm_neg, neg_sub]; exact hB.le
          · exact le_add_self
  have hmain : Xs + Xt ≤ ENNReal.ofReal C * (YB + ENNReal.ofReal (1 / (2 * C)) * (Xs + Xt)) :=
    (hC0 ξ h1 h2 h3 h4 h5 h6).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_left _ _)) hYA)
  by_cases hYt : YB = ⊤
  · rw [hYt, ENNReal.mul_top (by simp; linarith)]; exact le_top
  set Xr := (Xs + Xt).toReal with hXr
  set Yr := YB.toReal with hYr
  have hX : Xs + Xt = ENNReal.ofReal Xr := (ENNReal.ofReal_toReal (by finiteness)).symm
  have hY : YB = ENNReal.ofReal Yr := (ENNReal.ofReal_toReal hYt).symm
  have hXr0 : 0 ≤ Xr := ENNReal.toReal_nonneg
  have hYr0 : 0 ≤ Yr := ENNReal.toReal_nonneg
  rw [hX, hY, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add hYr0 (by positivity),
    ← ENNReal.ofReal_mul hC.le, ENNReal.ofReal_le_ofReal_iff (by positivity)] at hmain
  rw [hX, hY, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have e : C * (Yr + 1 / (2 * C) * Xr) = C * Yr + Xr / 2 := by field_simp
  rw [e] at hmain
  linarith

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff ENNReal NNReal

theorem solution {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (p : ℝ) (hp : 1 < p)
    (L : Submodule ℝ E) (A : E →L[ℝ] E) (hA : A.comp A = -ContinuousLinearMap.id ℝ E)
    (hL : IsCompl L (L.map (A : E →ₗ[ℝ] E))) :
    ∃ δ > 0, ∃ C : ℝ, ∀ B : E →L[ℝ] E, ‖B - A‖ < δ →
      ∀ ξ : ℂ → E, HasCompactSupport ξ → ContinuousOn ξ {z : ℂ | 0 ≤ z.im} →
      ContDiffOn ℝ 1 ξ {z : ℂ | 0 < z.im} → (∀ x : ℝ, ξ x ∈ L) →
      MemLp (fun z => fderiv ℝ ξ z 1) (ENNReal.ofReal p) (volume.restrict {z : ℂ | 0 < z.im}) →
      MemLp (fun z => fderiv ℝ ξ z Complex.I) (ENNReal.ofReal p)
        (volume.restrict {z : ℂ | 0 < z.im}) →
      eLpNorm (fun z => fderiv ℝ ξ z 1) (ENNReal.ofReal p) (volume.restrict {z : ℂ | 0 < z.im}) +
          eLpNorm (fun z => fderiv ℝ ξ z Complex.I) (ENNReal.ofReal p)
            (volume.restrict {z : ℂ | 0 < z.im}) ≤
        ENNReal.ofReal C * eLpNorm (fun z => fderiv ℝ ξ z 1 + B (fderiv ℝ ξ z Complex.I))
          (ENNReal.ofReal p) (volume.restrict {z : ℂ | 0 < z.im}) :=
  exists_eLpNorm_partials_le_halfPlane_of_norm_sub_lt_aux p hp L A hA hL
