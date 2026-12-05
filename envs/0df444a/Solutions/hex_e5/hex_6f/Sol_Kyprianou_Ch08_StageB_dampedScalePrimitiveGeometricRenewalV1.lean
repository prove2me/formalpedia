-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.dampedScalePrimitiveGeometricRenewalV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T12:20:36.50714+00:00
-- url     : https://prove2.me/submissions/68ef0f33-884a-4778-9eb2-7f892583303b

import Definitions.hex_b6.hex_d9.Def_Kyprianou_Ch08_Exercise83And810Drift_v3
import Theorems.hex_05.hex_34.Thm_Kyprianou_Ch08_StageB_discountedScaleCausalSubcriticalTailV1
import Theorems.hex_22.hex_6d.Thm_Kyprianou_Ch08_StageB_normalisedTiltedScalePrimitiveLaplaceV1
import Theorems.hex_76.hex_bc.Thm_Kyprianou_Ch08_StageB_positiveScalePrimitiveContinuousV1
import Theorems.hex_5d.hex_9e.Thm_Kyprianou_Ch08_StageB_descendingRenewalSeriesBothTransformsV1
import Theorems.hex_a8.hex_c7.Thm_Kyprianou_Ch08_StageB_finiteMeasureScaleCdfIdentificationV1
import Theorems.hex_3a.hex_58.Thm_Kyprianou_Ch08_StageB_finiteMeasureCdfPointwiseFromLaplaceV1
import Theorems.hex_3b.hex_e3.Thm_Kyprianou_Ch08_StageB_sourceUpperPassageTransformV1
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

open MeasureTheory ProbabilityTheory Set Filter Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal
set_option autoImplicit false

private theorem real_transform {μ : Measure ℝ} {f : ℝ → ℝ}
    (hf : Measurable f) (h0 : ∀ y, 0 ≤ f y) (c : ℝ) (hc : 0 ≤ c)
    (hL : (∫⁻ x, ENNReal.ofReal (f x) ∂μ) = ENNReal.ofReal c) :
    Integrable f μ ∧ (∫ x, f x ∂μ) = c := by
  refine ⟨⟨hf.aestronglyMeasurable, ?_⟩, ?_⟩
  · rw [hasFiniteIntegral_iff_enorm]
    simp_rw [Real.enorm_of_nonneg (h0 _)]
    rw [hL]
    exact ENNReal.ofReal_lt_top
  · have h := integral_eq_lintegral_of_nonneg_ae (μ := μ)
      (Filter.Eventually.of_forall h0) hf.aestronglyMeasurable
    rwa [hL, ENNReal.toReal_ofReal hc] at h

theorem solution (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (D : SpectrallyNegativeModel Ω P)
    (ψ W : ℝ → ℝ) (hψ : IsLaplaceExponent (SpectrallyNegativeModel.toData P D) ψ)
    (hBV : HasBoundedVariationTriplet D.gaussianCoefficient D.triplet.levyMeasure)
    (q θ : ℝ) (hq : 0 ≤ q) (hθ : 0 < θ) (hΦ : Phi ψ q < θ)
    (hW : IsQScale ψ q W) :
    let d := bvDrift (-D.triplet.drift) D.triplet.levyMeasure
    let K := descendingJumpTail D.triplet.levyMeasure
    let κ := (Ioi (0 : ℝ)).indicator (fun x => d⁻¹ * (Real.exp (-θ*x) * (K x + q)))
    let ν := (volume.restrict (Ioi (0 : ℝ))).withDensity (fun x => ENNReal.ofReal (κ x))
    let F := fun x : ℝ => Real.exp (-θ*x) * W x
    let U := fun x : ℝ => d * (F x + θ * ∫ y in (0 : ℝ)..x, F y)
    ∃ m : Measure ℝ, m univ ≠ ⊤ ∧ IsScaleMeasure U m ∧
      (∀ x : ℝ, 0 ≤ x → U x = (m (Iic x)).toReal) ∧
      (∀ A : Set ℝ, MeasurableSet A → m A = ∑' n : ℕ, measureConvolvePow ν n A) := by
  let d := bvDrift (-D.triplet.drift) D.triplet.levyMeasure
  let K := descendingJumpTail D.triplet.levyMeasure
  let κ := (Ioi (0 : ℝ)).indicator (fun x => d⁻¹ * (Real.exp (-θ*x) * (K x + q)))
  let μ := (volume : Measure ℝ).restrict (Ioi 0)
  let ν := μ.withDensity (fun x => ENNReal.ofReal (κ x))
  let F := fun x : ℝ => Real.exp (-θ*x) * W x
  let U := fun x : ℝ => d * (F x + θ * ∫ y in (0 : ℝ)..x, F y)
  obtain ⟨hd, hκm, hκI, hκ0, hκz, _, hκlt, hκLap⟩ :=
    discountedScaleCausalSubcriticalTailV1 Ω P D ψ hψ hBV q θ hq hθ hΦ
  have hDom := (sourceUpperPassageTransformV1 Ω P D ψ hψ).1 q hq
  have hFI : ContinuousOn F (Ici 0) := by
    change ContinuousOn (fun x => Real.exp (-θ*x) * W x) (Ici 0)
    exact (by fun_prop : ContinuousOn (fun x : ℝ => Real.exp (-θ*x)) (Ici 0)).mul hW.2.2.2.1
  have hF0 (x : ℝ) (hx : 0 ≤ x) : 0 ≤ F x :=
    mul_nonneg (Real.exp_nonneg _) (hW.2.2.1 _)
  obtain ⟨hUc, hU0⟩ := positiveScalePrimitiveContinuousV1 F hFI hF0 d θ hd.le hθ.le
  have hνμ : ν ≪ μ := withDensity_absolutelyContinuous _ _
  have hνsupp : ν (Iio 0) = 0 := by
    apply hνμ
    have hdj : Disjoint (Iio (0 : ℝ)) (Ioi 0) :=
      Set.disjoint_left.mpr (fun x hx hy => (not_lt_of_ge (show 0 < x from hy).le) hx)
    simp [μ, Measure.restrict_apply measurableSet_Iio, hdj.inter_eq]
  have hνac : ν ≪ (volume : Measure ℝ) :=
    hνμ.trans Measure.absolutelyContinuous_restrict
  have hκset : (∫ x, κ x) = ∫ x in Ioi (0 : ℝ), κ x := by
    rw [← integral_indicator measurableSet_Ioi]
    congr 1
    funext x
    by_cases hx : x ∈ Ioi (0 : ℝ)
    · simp [hx]
    · rw [indicator_of_notMem hx]
      exact hκz x (not_lt.mp hx)
  have hνgap : ν univ < 1 := by
    change μ.withDensity (fun x => ENNReal.ofReal (κ x)) univ < 1
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hκI.integrableOn (Eventually.of_forall hκ0),
      ← hκset]
    exact ENNReal.ofReal_lt_one.mpr hκlt
  obtain ⟨m, hmFin, hmSupp, hmAc, hmSum, hmLap⟩ :=
    descendingRenewalSeriesBothTransformsV1 ν hνsupp hνac hνgap
  haveI : IsFiniteMeasure m := ⟨hmFin.lt_top⟩
  have hSame (b : ℝ) (hb : 0 < b) :
      IntegrableOn (fun x => Real.exp (-b*x) * U x) (Ioi 0) volume ∧
      (∫ x in Ioi (0 : ℝ), Real.exp (-b*x) * U x) =
        (∫ x in Ioi (0 : ℝ), Real.exp (-b*x) * (m (Iic x)).toReal) ∧
      IntegrableOn (fun x => Real.exp (-b*x) * (m (Iic x)).toReal) (Ioi 0) volume := by
    let s := θ+b
    let z := (ψ s - q)/(d*s)
    have hs : 0 < s := add_pos hθ hb
    have hgap : 0 < ψ s - q :=
      sub_pos.mpr ((hDom.2 s hs.le).1 (hΦ.trans_le (le_add_of_nonneg_right hb.le)))
    have hz : 0 < z := div_pos hgap (mul_pos hd hs)
    let g := fun x : ℝ => Real.exp (-b*x)
    have hg : Measurable g := by fun_prop
    have hg0 (x : ℝ) : 0 ≤ g x := Real.exp_nonneg _
    have hgf : Integrable (fun x => g x * κ x) μ := by
      apply hκI.integrableOn.mono' ((hg.mul hκm).aestronglyMeasurable)
      filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with x hx
      change ‖g x * κ x‖ ≤ κ x
      have hgx : 0 ≤ g x := Real.exp_nonneg _
      rw [Real.norm_of_nonneg (mul_nonneg hgx (hκ0 x))]
      exact mul_le_of_le_one_left (hκ0 x)
        (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hb.le)
          (show 0 < x from hx).le))
    have hνLap : (∫⁻ x, ENNReal.ofReal (g x) ∂ν) = ENNReal.ofReal (1-z) := by
      change (∫⁻ x, ENNReal.ofReal (g x) ∂μ.withDensity (fun x => ENNReal.ofReal (κ x))) = _
      rw [lintegral_withDensity_eq_lintegral_mul _ hκm.ennreal_ofReal hg.ennreal_ofReal]
      change (∫⁻ x, ENNReal.ofReal (κ x) * ENNReal.ofReal (g x) ∂μ) = _
      have he (x : ℝ) : ENNReal.ofReal (κ x) * ENNReal.ofReal (g x) =
          ENNReal.ofReal (g x * κ x) := by
        rw [mul_comm, ENNReal.ofReal_mul (hg0 x)]
      simp_rw [he]
      rw [← ofReal_integral_eq_lintegral_ofReal hgf
        (Eventually.of_forall (fun x => mul_nonneg (Real.exp_nonneg _) (hκ0 x)))]
      exact congrArg ENNReal.ofReal (hκLap b hb.le)
    have hzle : z ≤ 1 := by
      have hPos : 0 ≤ ∫ x, g x * κ x ∂μ :=
        integral_nonneg (fun x => mul_nonneg (Real.exp_nonneg _) (hκ0 x))
      exact sub_nonneg.mp ((hκLap b hb.le) ▸ hPos)
    let L := d * s / (b * (ψ s - q))
    have hL : 0 ≤ L := (div_pos (mul_pos hd hs) (mul_pos hb hgap)).le
    have hCdfM : Measurable (fun x : ℝ => (m (Iic x)).toReal) :=
      (Monotone.measurable fun _ _ hxy => measure_mono (Iic_subset_Iic.mpr hxy)).ennreal_toReal
    have hh : (∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (g x * (m (Iic x)).toReal)) =
        ENNReal.ofReal L := by
      have hL' := (hmLap b hb).2
      change (∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (g x) * m (Iic x)) =
        ENNReal.ofReal (1/b) * (1 - (∫⁻ x, ENNReal.ofReal (g x) ∂ν))⁻¹ at hL'
      have he (x : ℝ) : ENNReal.ofReal (g x * (m (Iic x)).toReal) =
          ENNReal.ofReal (g x) * m (Iic x) := by
        rw [ENNReal.ofReal_mul (hg0 x), ENNReal.ofReal_toReal (measure_ne_top _ _)]
      simp_rw [he]
      rw [hL', hνLap, show (1 : ℝ≥0∞) = ENNReal.ofReal 1 by simp,
        ← ENNReal.ofReal_sub _ (sub_nonneg.mpr hzle), show 1 - (1-z) = z by ring,
        ← ENNReal.ofReal_inv_of_pos hz, ← ENNReal.ofReal_mul (div_nonneg zero_le_one hb.le)]
      congr 1
      dsimp [L, z]
      field_simp [hd.ne', hs.ne', hb.ne', hgap.ne'] <;> ring
    have hCdf := real_transform (hg.mul hCdfM)
      (fun x => mul_nonneg (Real.exp_nonneg _) ENNReal.toReal_nonneg) L hL hh
    have hU := normalisedTiltedScalePrimitiveLaplaceV1 ψ W q θ d hθ hΦ hW hDom b hb
    exact ⟨hU.1, hU.2.trans hCdf.2.symm, hCdf.1⟩

  exact ⟨m, hmFin,
    finiteMeasureScaleCdfIdentificationV1 m hmSupp hmAc U hUc (fun x hx => hU0 x hx.le) hSame,
    finiteMeasureCdfPointwiseFromLaplaceV1 m hmSupp hmAc U hUc (fun x hx => hU0 x hx.le) hSame,
    hmSum⟩
