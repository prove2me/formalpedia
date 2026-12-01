-- Prove2me | solution 1 for MinimumBinaryRefinement.minimum_binary_refinement_gain_at_fixed_variance
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-11-30T21:00:42.386954+00:00
-- url     : https://prove2.me/submissions/8925aa4a-648d-41c9-87d5-6798959161f3

import Definitions.hex_82.hex_0a.Def_T69S01Refinement
import Mathlib.Tactic.Linarith

namespace MinimumBinaryRefinement
open MeasureTheory

/-- The pointwise inequality behind the affine lower bound in the lower-half
case: on `[0,1]`, the quadratic is bounded by the affine function plus its
positive-part correction. -/
theorem sq_le_half_add_posPart (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    x ^ 2 ≤ x / 2 + max (x - 1 / 2) 0 := by
  rcases hx with ⟨hx0, hx1⟩
  by_cases h : x ≤ 1 / 2
  · rw [max_eq_right (show x - 1 / 2 ≤ 0 by linarith)]
    nlinarith [mul_nonneg hx0 (show 1 / 2 - x ≥ 0 by linarith)]
  · rw [max_eq_left (show 0 ≤ x - 1 / 2 by linarith)]
    nlinarith [mul_nonneg (show 0 ≤ 1 - x by linarith)
      (show 0 ≤ x - 1 / 2 by linarith)]

theorem integral_sq_le_mean_half_add_posPart
    (μ : MeasureTheory.Measure ℝ) (q v : ℝ)
    (h : Admissible μ q v) :
    (∫ x, x ^ 2 ∂μ) ≤ q / 2 + ∫ x, max (x - 1 / 2) 0 ∂μ := by
  rcases h with ⟨hprob, hsupport, hx, hcenter, hmean, hvariance⟩
  have hsq : Integrable (fun x : ℝ => x ^ 2) μ := by
    have haux : Integrable (fun x : ℝ => (x - q) ^ 2 + 2 * q * x - q ^ 2) μ :=
      (hcenter.add (hx.const_mul (2 * q))).sub (integrable_const (q ^ 2))
    have hEq : (fun x : ℝ => (x - q) ^ 2 + 2 * q * x - q ^ 2) =
        (fun x => x ^ 2) := by
      funext x
      ring
    exact hEq ▸ haux
  have hpos : Integrable (fun x : ℝ => max (x - 1 / 2) 0) μ := by
    apply (hx.norm.add (integrable_const (1 : ℝ))).mono'
      (((continuous_id.sub continuous_const).max continuous_const).aestronglyMeasurable)
    filter_upwards [] with x
    rw [Real.norm_of_nonneg (le_max_right _ _)]
    calc
      max (x - 1 / 2) 0 ≤ |x| + 1 :=
        max_le (by nlinarith [le_abs_self x]) (by positivity)
      _ = ‖x‖ + 1 := by rw [Real.norm_eq_abs]
  have hlinear : Integrable (fun x : ℝ => x / 2) μ := by
    convert hx.const_mul (1 / 2 : ℝ) using 1 <;> ext x <;> ring
  have hpoint : (fun x : ℝ => x ^ 2) ≤ᵐ[μ]
      (fun x => x / 2 + max (x - 1 / 2) 0) := by
    filter_upwards [hsupport] with x hx
    exact sq_le_half_add_posPart x hx
  have hmono := integral_mono_ae hsq (hlinear.add hpos) hpoint
  calc
    (∫ x, x ^ 2 ∂μ) ≤ ∫ x, x / 2 + max (x - 1 / 2) 0 ∂μ := hmono
    _ = (∫ x, x / 2 ∂μ) + ∫ x, max (x - 1 / 2) 0 ∂μ :=
      integral_add hlinear hpos
    _ = q / 2 + ∫ x, max (x - 1 / 2) 0 ∂μ := by
      simp [integral_div, hmean]

theorem second_moment_eq_mean_sq_add_variance
    (μ : MeasureTheory.Measure ℝ) (q v : ℝ)
    (h : Admissible μ q v) :
    (∫ x, x ^ 2 ∂μ) = q ^ 2 + v := by
  rcases h with ⟨hprob, hsupport, hx, hcenter, hmean, hvariance⟩
  have haux : Integrable (fun x : ℝ => (x - q) ^ 2 + 2 * q * x - q ^ 2) μ :=
    (hcenter.add (hx.const_mul (2 * q))).sub (integrable_const (q ^ 2))
  have hsq : Integrable (fun x : ℝ => x ^ 2) μ := by
    convert haux using 1
    ext x
    ring
  have hfun : (fun x : ℝ => x ^ 2) =
      (fun x => (x - q) ^ 2 + 2 * q * x - q ^ 2) := by
    funext x
    ring
  rw [hfun]
  calc
    (∫ x, (x - q) ^ 2 + 2 * q * x - q ^ 2 ∂μ) =
        (∫ x, (x - q) ^ 2 + 2 * q * x ∂μ) - ∫ x, q ^ 2 ∂μ := by
          convert integral_sub (hcenter.add (hx.const_mul (2 * q)))
            (integrable_const (q ^ 2)) using 1 <;> congr 1 <;> ring
    _ = (∫ x, (x - q) ^ 2 ∂μ) +
        (∫ x, 2 * q * x ∂μ) - ∫ x, q ^ 2 ∂μ := by
          rw [integral_add hcenter (hx.const_mul (2 * q))]
    _ = q ^ 2 + v := by
          have hlin : (∫ x, 2 * q * x ∂μ) = 2 * q * q := by
            rw [integral_const_mul, hmean]
          have hconst : (∫ x, q ^ 2 ∂μ) = q ^ 2 := by
            simp [hprob.measure_univ]
          rw [hvariance, hlin, hconst]
          ring

theorem binaryGain_eq_two_posPart
    (μ : MeasureTheory.Measure ℝ) (q v : ℝ)
    (h : Admissible μ q v) (hq : q ≤ 1 / 2) :
    binaryGain μ q = 2 * ∫ x, max (x - 1 / 2) 0 ∂μ := by
  rcases h with ⟨hprob, hsupport, hx, hcenter, hmean, hvariance⟩
  have hpos : Integrable (fun x : ℝ => max (x - 1 / 2) 0) μ := by
    apply (hx.norm.add (integrable_const (1 : ℝ))).mono'
      (((continuous_id.sub continuous_const).max continuous_const).aestronglyMeasurable)
    filter_upwards [] with x
    rw [Real.norm_of_nonneg (le_max_right _ _)]
    calc
      max (x - 1 / 2) 0 ≤ |x| + 1 :=
        max_le (by nlinarith [le_abs_self x]) (by positivity)
      _ = ‖x‖ + 1 := by rw [Real.norm_eq_abs]
  have hrep : (fun x : ℝ => max x (1 - x)) =ᵐ[μ]
      (fun x => 1 - x + 2 * max (x - 1 / 2) 0) := by
    filter_upwards [hsupport] with x hx
    by_cases hxhalf : x ≤ 1 / 2
    · rw [max_eq_right (by linarith), max_eq_right (by linarith)]
      ring
    · rw [max_eq_left (by linarith), max_eq_left (by linarith)]
      ring
  have hbase : Integrable (fun x : ℝ => 1 - x + 2 * max (x - 1 / 2) 0) μ :=
    ((integrable_const (1 : ℝ)).sub hx).add (hpos.const_mul 2)
  have hconstsub : (∫ x : ℝ, 1 - x ∂μ) = 1 - q := by
    have hsub := integral_sub (integrable_const (1 : ℝ)) hx
    have hconst : (∫ x : ℝ, (1 : ℝ) ∂μ) = 1 := by simp
    rw [show (fun x : ℝ => 1 - x) = (fun x => (1 : ℝ) - x) by rfl,
      hsub, hconst, hmean]
  have hvalue : refinedAccuracy μ = 1 - q +
      2 * ∫ x, max (x - 1 / 2) 0 ∂μ := by
    unfold refinedAccuracy
    calc
      (∫ x, max x (1 - x) ∂μ) =
          ∫ x, 1 - x + 2 * max (x - 1 / 2) 0 ∂μ := integral_congr_ae hrep
      _ = (∫ x, 1 - x ∂μ) + ∫ x, 2 * max (x - 1 / 2) 0 ∂μ :=
        integral_add ((integrable_const (1 : ℝ)).sub hx) (hpos.const_mul 2)
      _ = 1 - q + 2 * ∫ x, max (x - 1 / 2) 0 ∂μ := by
        rw [hconstsub, integral_const_mul]
  unfold binaryGain
  rw [hvalue]
  simp [coarseAccuracy, max_eq_right (show q ≤ 1 - q by linarith)]

theorem binaryGain_lower_bound_lowerHalf
    (μ : MeasureTheory.Measure ℝ) (q v : ℝ)
    (h : Admissible μ q v) (hq : q ≤ 1 / 2) :
    max 0 (2 * ((|q - 1 / 2|) ^ 2 + v) - |q - 1 / 2|) ≤
      binaryGain μ q := by
  have hsecond := second_moment_eq_mean_sq_add_variance μ q v h
  have hmoment := integral_sq_le_mean_half_add_posPart μ q v h
  rw [hsecond] at hmoment
  have hgain := binaryGain_eq_two_posPart μ q v h hq
  have hnonneg : 0 ≤ ∫ x, max (x - 1 / 2) 0 ∂μ := by
    apply integral_nonneg_of_ae
    filter_upwards [] with x
    exact le_max_right _ _
  rw [hgain]
  have habs : |q - 1 / 2| = 1 / 2 - q := by
    calc
      |q - 1 / 2| = -(q - 1 / 2) := abs_of_nonpos (sub_nonpos.mpr hq)
      _ = 1 / 2 - q := by ring
  rw [habs]
  apply max_le
  · positivity
  · nlinarith [hmoment]

/-- The endpoint/midpoint masses in the lower-half, high-second-moment
extremizer are nonnegative and have the prescribed mass, mean, and second
moment. -/
theorem threePointMasses
    (q s : ℝ) (hq0 : 0 ≤ q) (hq : q ≤ 1 / 2)
    (hsLower : q / 2 ≤ s) (hsUpper : s ≤ q) :
    0 ≤ 1 - 3 * q + 2 * s ∧
    0 ≤ 4 * (q - s) ∧
    0 ≤ 2 * s - q ∧
    (1 - 3 * q + 2 * s) + 4 * (q - s) + (2 * s - q) = 1 ∧
    (4 * (q - s)) / 2 + (2 * s - q) = q ∧
    (4 * (q - s)) / 4 + (2 * s - q) = s := by
  have h0 : 0 ≤ 1 - 3 * q + 2 * s := by nlinarith
  have hmid : 0 ≤ 4 * (q - s) := by nlinarith
  have h1 : 0 ≤ 2 * s - q := by nlinarith
  refine ⟨h0, hmid, h1, ?_, ?_, ?_⟩ <;> ring
theorem admissible_reflection
    (μ : Measure ℝ) (q v : ℝ) (h : Admissible μ q v) :
    Admissible (Measure.map (fun x : ℝ => 1 - x) μ) (1 - q) v := by
  rcases h with ⟨hprob, hsupport, hx, hcenter, hmean, hvariance⟩
  let R : ℝ → ℝ := fun x => 1 - x
  have hR : Measurable R := by fun_prop
  let μR := Measure.map R μ
  have hprobR : IsProbabilityMeasure μR := by
    dsimp [μR]
    exact Measure.isProbabilityMeasure_map hR.aemeasurable
  have hsupportR : ∀ᵐ y ∂μR, y ∈ Set.Icc (0 : ℝ) 1 := by
    rw [ae_map_iff hR.aemeasurable (by measurability)]
    filter_upwards [hsupport] with x hx
    simp only [R, Set.mem_Icc] at hx ⊢
    constructor <;> linarith
  have hmeanComp : Integrable (fun x : ℝ => 1 - x) μ := by
    convert (integrable_const (1 : ℝ)).sub hx using 1 <;> ext x <;> rfl
  have hmeanRint : Integrable (fun y : ℝ => y) μR := by
    apply (integrable_map_measure (by fun_prop) hR.aemeasurable).mpr
    simpa [Function.comp_def, R] using hmeanComp
  have hcenterComp : Integrable (fun x : ℝ => (1 - x - (1 - q)) ^ 2) μ := by
    convert hcenter using 1 <;> ext x <;> ring
  have hcenterR : Integrable (fun y : ℝ => (y - (1 - q)) ^ 2) μR := by
    apply (integrable_map_measure (by fun_prop) hR.aemeasurable).mpr
    simpa [Function.comp_def, R] using hcenterComp
  have hmeanR : (∫ y, y ∂μR) = 1 - q := by
    calc
      (∫ y, y ∂μR) = ∫ x, 1 - x ∂μ := by
        simpa [μR, R] using
          (integral_map hR.aemeasurable (by fun_prop) :
            (∫ y : ℝ, y ∂Measure.map R μ) = ∫ x, (fun y : ℝ => y) (R x) ∂μ)
      _ = 1 - q := by
        rw [integral_sub (integrable_const (1 : ℝ)) hx]
        simp [hmean]
  have hvarianceR : (∫ y, (y - (1 - q)) ^ 2 ∂μR) = v := by
    calc
      (∫ y, (y - (1 - q)) ^ 2 ∂μR) =
          ∫ x, (1 - x - (1 - q)) ^ 2 ∂μ := by
        simpa [μR, R] using
          (integral_map hR.aemeasurable (by fun_prop) :
            (∫ y : ℝ, (y - (1 - q)) ^ 2 ∂Measure.map R μ) =
              ∫ x, ((fun y : ℝ => (y - (1 - q)) ^ 2) (R x)) ∂μ)
      _ = ∫ x, (x - q) ^ 2 ∂μ := by
        apply integral_congr_ae
        filter_upwards [] with x
        ring
      _ = v := hvariance
  exact ⟨hprobR, hsupportR, hmeanRint, hcenterR, hmeanR, hvarianceR⟩

theorem binaryGain_reflection
    (μ : Measure ℝ) (q v : ℝ) (h : Admissible μ q v) :
    binaryGain (Measure.map (fun x : ℝ => 1 - x) μ) (1 - q) =
      binaryGain μ q := by
  let R : ℝ → ℝ := fun x => 1 - x
  have hR : Measurable R := by fun_prop
  have hrefined : refinedAccuracy (Measure.map R μ) = refinedAccuracy μ := by
    unfold refinedAccuracy
    calc
      (∫ y, max y (1 - y) ∂Measure.map R μ) =
          ∫ x, max (1 - x) (1 - (1 - x)) ∂μ := by
            simpa [R] using
              (integral_map hR.aemeasurable (by fun_prop) :
                (∫ y : ℝ, max y (1 - y) ∂Measure.map R μ) =
                  ∫ x, (fun y : ℝ => max y (1 - y)) (R x) ∂μ)
      _ = ∫ x, max x (1 - x) ∂μ := by
            apply integral_congr_ae
            filter_upwards [] with x
            rw [show 1 - (1 - x) = x by ring, max_comm]
  unfold binaryGain
  rw [hrefined]
  simp [coarseAccuracy, max_comm]

theorem binaryGain_lower_bound_upperHalf
    (μ : Measure ℝ) (q v : ℝ)
    (h : Admissible μ q v) (hq : 1 / 2 ≤ q) :
    max 0 (2 * ((|q - 1 / 2|) ^ 2 + v) - |q - 1 / 2|) ≤
      binaryGain μ q := by
  have hreflect := admissible_reflection μ q v h
  have hlow := binaryGain_lower_bound_lowerHalf
    (Measure.map (fun x : ℝ => 1 - x) μ) (1 - q) v hreflect (by linarith)
  have hs : |(1 - q) - 1 / 2| = |q - 1 / 2| := by
    calc
      |(1 - q) - 1 / 2| = |-(q - 1 / 2)| := by congr 1 <;> ring
      _ = |q - 1 / 2| := abs_neg _
  rw [binaryGain_reflection μ q v h] at hlow
  rw [hs] at hlow
  exact hlow
end MinimumBinaryRefinement

namespace MinimumBinaryRefinement
open MeasureTheory
noncomputable section

/-- A finitely supported nonnegative measure with up to three atoms. -/
def threeAtoms (x y z a b c : ℝ) : Measure ℝ :=
  ENNReal.ofReal a • Measure.dirac x +
  ENNReal.ofReal b • Measure.dirac y +
  ENNReal.ofReal c • Measure.dirac z

lemma weighted_dirac_integrable (x a : ℝ) (f : ℝ → ℝ) :
    Integrable f (ENNReal.ofReal a • Measure.dirac x) := by
  by_cases h : ENNReal.ofReal a = 0
  · simp [h]
  · exact (integrable_smul_measure h ENNReal.ofReal_ne_top).2 (integrable_dirac (by simp))

lemma threeAtoms_integrable (x y z a b c : ℝ) (f : ℝ → ℝ) :
    Integrable f (threeAtoms x y z a b c) := by
  unfold threeAtoms
  exact integrable_add_measure.mpr ⟨integrable_add_measure.mpr
    ⟨weighted_dirac_integrable x a f, weighted_dirac_integrable y b f⟩,
    weighted_dirac_integrable z c f⟩

lemma threeAtoms_integral (x y z a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (f : ℝ → ℝ) :
    (∫ t, f t ∂(threeAtoms x y z a b c)) = a * f x + b * f y + c * f z := by
  unfold threeAtoms
  rw [integral_add_measure (integrable_add_measure.mpr
      ⟨weighted_dirac_integrable x a f, weighted_dirac_integrable y b f⟩)
      (weighted_dirac_integrable z c f),
    integral_add_measure (weighted_dirac_integrable x a f) (weighted_dirac_integrable y b f)]
  simp [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal, ha, hb, hc]

lemma threeAtoms_probability (x y z a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hsum : a + b + c = 1) : IsProbabilityMeasure (threeAtoms x y z a b c) := by
  rw [isProbabilityMeasure_iff]
  simp only [threeAtoms, Measure.add_apply, Measure.smul_apply, Measure.dirac_apply_of_mem
    (Set.mem_univ _), smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add ha hb, ← ENNReal.ofReal_add (add_nonneg ha hb) hc, hsum]
  norm_num

lemma threeAtoms_support (x y z a b c : ℝ)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1)
    (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    ∀ᵐ t ∂(threeAtoms x y z a b c), t ∈ Set.Icc (0 : ℝ) 1 := by
  rw [ae_iff]
  rcases hx with ⟨hx0, hx1⟩
  rcases hy with ⟨hy0, hy1⟩
  rcases hz with ⟨hz0, hz1⟩
  simp [threeAtoms, Measure.add_apply, Measure.smul_apply, Measure.dirac_apply,
    hx0, hx1, hy0, hy1, hz0, hz1]

lemma threeAtoms_admissible (x y z a b c q v : ℝ)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1)
    (hz : z ∈ Set.Icc (0 : ℝ) 1) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hsum : a + b + c = 1) (hmean : a * x + b * y + c * z = q)
    (hsecond : a * x ^ 2 + b * y ^ 2 + c * z ^ 2 = q ^ 2 + v) :
    Admissible (threeAtoms x y z a b c) q v := by
  refine ⟨threeAtoms_probability x y z a b c ha hb hc hsum,
    threeAtoms_support x y z a b c hx hy hz,
    threeAtoms_integrable x y z a b c _, threeAtoms_integrable x y z a b c _, ?_, ?_⟩
  · rw [threeAtoms_integral x y z a b c ha hb hc]
    exact hmean
  · rw [threeAtoms_integral x y z a b c ha hb hc]
    calc
      _ = (a * x ^ 2 + b * y ^ 2 + c * z ^ 2) -
          2 * q * (a * x + b * y + c * z) + q ^ 2 * (a + b + c) := by ring
      _ = v := by rw [hsecond, hmean, hsum]; ring

theorem highMoment_lowerHalf_attainment (q v : ℝ)
    (hq0 : 0 ≤ q) (hq : q ≤ 1 / 2) (hv : 0 ≤ v)
    (hlower : q / 2 ≤ q ^ 2 + v) (hupper : q ^ 2 + v ≤ q) :
    ∃ μ : Measure ℝ, Admissible μ q v ∧
      binaryGain μ q = max 0 (2 * ((|q - 1 / 2|) ^ 2 + v) - |q - 1 / 2|) := by
  let s := q ^ 2 + v
  let a := 1 - 3 * q + 2 * s
  let b := 4 * (q - s)
  let c := 2 * s - q
  have ha : 0 ≤ a := by dsimp [a, s]; nlinarith
  have hb : 0 ≤ b := by dsimp [b, s]; nlinarith
  have hc : 0 ≤ c := by dsimp [c, s]; nlinarith
  have hsum : a + b + c = 1 := by dsimp [a, b, c]; ring
  have hmean : a * 0 + b * (1 / 2) + c * 1 = q := by dsimp [a, b, c]; ring
  have hsecond : a * 0 ^ 2 + b * (1 / 2) ^ 2 + c * 1 ^ 2 = q ^ 2 + v := by
    dsimp [a, b, c, s]
    ring
  refine ⟨threeAtoms 0 (1 / 2) 1 a b c,
    threeAtoms_admissible 0 (1 / 2) 1 a b c q v
      (by norm_num) (by norm_num) (by norm_num) ha hb hc hsum hmean hsecond, ?_⟩
  have habs : |q - 1 / 2| = 1 / 2 - q := by rw [abs_of_nonpos (by linarith)]; ring
  have hbound : 0 ≤ 2 * ((1 / 2 - q) ^ 2 + v) - (1 / 2 - q) := by nlinarith
  unfold binaryGain refinedAccuracy coarseAccuracy
  rw [threeAtoms_integral 0 (1 / 2) 1 a b c ha hb hc]
  rw [habs, max_eq_right (show q ≤ 1 - q by linarith), max_eq_right hbound]
  dsimp [a, b, c, s]
  norm_num
  ring

theorem lowMoment_lowerHalf_attainment (q v : ℝ)
    (hq0 : 0 ≤ q) (hq : q ≤ 1 / 2) (hv : 0 ≤ v)
    (hlow : q ^ 2 + v ≤ q / 2) (hupper : q ^ 2 + v ≤ q) :
    ∃ μ : Measure ℝ, Admissible μ q v ∧
      binaryGain μ q = max 0 (2 * ((|q - 1 / 2|) ^ 2 + v) - |q - 1 / 2|) := by
  by_cases hqzero : q = 0
  · subst q
    have hvzero : v = 0 := by nlinarith
    subst v
    refine ⟨threeAtoms 0 0 0 1 0 0,
      threeAtoms_admissible 0 0 0 1 0 0 0 0
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num), ?_⟩
    unfold binaryGain refinedAccuracy coarseAccuracy
    rw [threeAtoms_integral 0 0 0 1 0 0 (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  · have hqpos : 0 < q := lt_of_le_of_ne hq0 (Ne.symm hqzero)
    let s := q ^ 2 + v
    let t := s / q
    let b := q ^ 2 / s
    let a := 1 - b
    have hspos : 0 < s := by dsimp [s]; positivity
    have ht0 : 0 ≤ t := div_nonneg (le_of_lt hspos) hq0
    have htHalf : t ≤ 1 / 2 := by
      apply (div_le_iff₀ hqpos).2
      dsimp [s]
      nlinarith
    have hb : 0 ≤ b := div_nonneg (sq_nonneg q) (le_of_lt hspos)
    have hb1 : b ≤ 1 := by
      apply (div_le_one hspos).2
      dsimp [s]
      linarith
    have ha : 0 ≤ a := sub_nonneg.mpr hb1
    have hsum : a + b + 0 = 1 := by dsimp [a]; ring
    have hmean : a * 0 + b * t + 0 * 0 = q := by
      dsimp [b, t]
      field_simp [ne_of_gt hspos, ne_of_gt hqpos] <;> ring
    have hsecond : a * 0 ^ 2 + b * t ^ 2 + 0 * 0 ^ 2 = q ^ 2 + v := by
      dsimp [b, t]
      rw [show q ^ 2 + v = s by rfl]
      field_simp [ne_of_gt hspos, ne_of_gt hqpos] <;> ring
    refine ⟨threeAtoms 0 t 0 a b 0,
      threeAtoms_admissible 0 t 0 a b 0 q v
        (by norm_num) ⟨ht0, by linarith⟩ (by norm_num) ha hb (by norm_num)
        hsum hmean hsecond, ?_⟩
    have habs : |q - 1 / 2| = 1 / 2 - q := by rw [abs_of_nonpos (by linarith)]; ring
    have hbound : 2 * ((1 / 2 - q) ^ 2 + v) - (1 / 2 - q) ≤ 0 := by nlinarith
    unfold binaryGain refinedAccuracy coarseAccuracy
    rw [threeAtoms_integral 0 t 0 a b 0 ha hb (by norm_num)]
    rw [habs, max_eq_right (show q ≤ 1 - q by linarith), max_eq_left hbound,
      max_eq_right (show t ≤ 1 - t by linarith)]
    norm_num at hsum hmean ⊢
    nlinarith

theorem admissible_moment_bounds (μ : Measure ℝ) (q v : ℝ) (h : Admissible μ q v)
    (hsecond : (∫ x, x ^ 2 ∂μ) = q ^ 2 + v) :
    0 ≤ q ∧ 0 ≤ v ∧ q ^ 2 + v ≤ q := by
  rcases h with ⟨hprob, hsupport, hx, hcenter, hmean, hvariance⟩
  have hq : 0 ≤ q := by
    rw [← hmean]
    apply integral_nonneg_of_ae
    filter_upwards [hsupport] with x hx
    exact hx.1
  have hv : 0 ≤ v := by
    rw [← hvariance]
    exact integral_nonneg (fun x => sq_nonneg (x - q))
  have hsq : Integrable (fun x : ℝ => x ^ 2) μ := by
    have haux : Integrable (fun x : ℝ => (x - q) ^ 2 + 2 * q * x - q ^ 2) μ :=
      (hcenter.add (hx.const_mul (2 * q))).sub (integrable_const (q ^ 2))
    convert haux using 1
    ext x
    ring
  have hpoint : (fun x : ℝ => x ^ 2) ≤ᵐ[μ] (fun x => x) := by
    filter_upwards [hsupport] with x hx
    nlinarith [mul_nonneg hx.1 (show 0 ≤ 1 - x by linarith [hx.2])]
  have hbound := integral_mono_ae hsq hx hpoint
  rw [hsecond, hmean] at hbound
  exact ⟨hq, hv, hbound⟩

end
end MinimumBinaryRefinement

open MeasureTheory MinimumBinaryRefinement

/-- The original arbitrary-probability-measure statement, including attainment. -/
theorem solution (q v : ℝ)
    (hFeasible : ∃ μ : Measure ℝ, Admissible μ q v) :
    ∃ μstar : Measure ℝ, Admissible μstar q v ∧
      (∀ μ : Measure ℝ, Admissible μ q v →
        max 0 (2 * ((|q - 1 / 2|) ^ 2 + v) - |q - 1 / 2|) ≤ binaryGain μ q) ∧
      binaryGain μstar q = max 0 (2 * ((|q - 1 / 2|) ^ 2 + v) - |q - 1 / 2|) := by
  obtain ⟨μ0, h0⟩ := hFeasible
  have hLower : ∀ μ : Measure ℝ, Admissible μ q v →
      max 0 (2 * ((|q - 1 / 2|) ^ 2 + v) - |q - 1 / 2|) ≤ binaryGain μ q := by
    intro μ hμ
    by_cases hq : q ≤ 1 / 2
    · exact binaryGain_lower_bound_lowerHalf μ q v hμ hq
    · exact binaryGain_lower_bound_upperHalf μ q v hμ (by linarith)
  have hAttainLow : ∀ q' : ℝ, q' ≤ 1 / 2 →
      (∃ μ : Measure ℝ, Admissible μ q' v) →
      ∃ μ : Measure ℝ, Admissible μ q' v ∧
        binaryGain μ q' = max 0 (2 * ((|q' - 1 / 2|) ^ 2 + v) - |q' - 1 / 2|) := by
    intro q' hq' ⟨μ, hμ⟩
    have hsecond := second_moment_eq_mean_sq_add_variance μ q' v hμ
    obtain ⟨hq0, hv, hupper⟩ := admissible_moment_bounds μ q' v hμ hsecond
    by_cases hlow : q' ^ 2 + v ≤ q' / 2
    · exact lowMoment_lowerHalf_attainment q' v hq0 hq' hv hlow hupper
    · exact highMoment_lowerHalf_attainment q' v hq0 hq' hv (by linarith) hupper
  by_cases hq : q ≤ 1 / 2
  · obtain ⟨μ, hμ, hgain⟩ := hAttainLow q hq ⟨μ0, h0⟩
    exact ⟨μ, hμ, hLower, hgain⟩
  · have hreflect := admissible_reflection μ0 q v h0
    obtain ⟨μ, hμ, hgain⟩ := hAttainLow (1 - q) (by linarith) ⟨_, hreflect⟩
    have hμ' : Admissible (Measure.map (fun x : ℝ => 1 - x) μ) q v := by
      simpa using admissible_reflection μ (1 - q) v hμ
    have habs : |(1 - q) - 1 / 2| = |q - 1 / 2| := by
      calc
        |(1 - q) - 1 / 2| = |-(q - 1 / 2)| := by congr 1 <;> ring
        _ = |q - 1 / 2| := abs_neg _
    have hgain' : binaryGain (Measure.map (fun x : ℝ => 1 - x) μ) q =
        max 0 (2 * ((|q - 1 / 2|) ^ 2 + v) - |q - 1 / 2|) := by
      have hsym := binaryGain_reflection μ (1 - q) v hμ
      simp only [sub_sub_cancel] at hsym
      rw [hsym, hgain, habs]
    exact ⟨_, hμ', hLower, hgain'⟩

#print axioms solution
