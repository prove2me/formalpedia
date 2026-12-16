-- Prove2me | solution 1 for Chemotaxis.Paper1.exists_capWeightedMovingHeat_rawDQL2_le_const_add_invSqrt
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-16T01:44:02.170728+00:00
-- url     : https://prove2.me/submissions/2291c32c-d09a-45a7-8218-ce29db2ab2f4

import Definitions.hex_26.hex_4c.Def_Chemotaxis_Paper1_WholeLineCauchySemigroupRestart
import Definitions.hex_38.hex_12.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityConjugation
import Definitions.hex_f6.hex_ec.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityDuhamel
import Definitions.hex_7d.hex_e6.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityMild
import Definitions.hex_a3.hex_83.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityRawDQIdentity
import Definitions.hex_13.hex_73.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityRestart
import Mathlib
import Theorems.hex_3a.hex_5d.Thm_Chemotaxis_Paper1_capWeight_segmentAverage_sq_integrable_and_integral_le

set_option maxSynthPendingDepth 3

section
open Filter MeasureTheory Set
noncomputable section
namespace Chemotaxis.Paper1
theorem capWeight_continuous (eta R : ℝ) :
    Continuous (capWeight eta R) := by
  unfold capWeight
  apply Continuous.div₀
  · fun_prop
  · fun_prop
  · intro z
    positivity
theorem capWeight_deriv_eq (eta R z : ℝ) :
    deriv (capWeight eta R) z =
      2 * eta * capWeight eta R z /
        (1 + Real.exp (2 * eta * (z - R))) :=
  (capWeight_hasDerivAt eta R z).deriv
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.PDE
open Chemotaxis.Paper1
open Filter MeasureTheory Set
noncomputable section
namespace Chemotaxis.Paper1
theorem weightedMovingHeat_conjugation_kernel_identity
    {t : ℝ} (ht : 0 < t) (eta c x y : ℝ) :
    Real.exp (eta * x) * heatKernel t (x + c * t - y) =
      weightedMovingHeatGrowth eta c t *
        (weightedMovingHeatMarkovKernel eta c t x y *
          Real.exp (eta * y)) := by
  have ht0 : t ≠ 0 := ne_of_gt ht
  have hexponent :
      eta * x + -(x + c * t - y) ^ 2 / (4 * t) =
        (eta ^ 2 - c * eta) * t +
          (-(x + (c - 2 * eta) * t - y) ^ 2 / (4 * t) + eta * y) := by
    field_simp [ht0]
    ring
  unfold weightedMovingHeatGrowth weightedMovingHeatMarkovKernel heatKernel
  calc
    Real.exp (eta * x) *
        (1 / Real.sqrt (4 * Real.pi * t) *
          Real.exp (-(x + c * t - y) ^ 2 / (4 * t))) =
        (1 / Real.sqrt (4 * Real.pi * t)) *
          Real.exp
            (eta * x + -(x + c * t - y) ^ 2 / (4 * t)) := by
      rw [Real.exp_add]
      ring
    _ = (1 / Real.sqrt (4 * Real.pi * t)) *
        Real.exp ((eta ^ 2 - c * eta) * t +
          (-(x + (c - 2 * eta) * t - y) ^ 2 / (4 * t) +
            eta * y)) := by rw [hexponent]
    _ = Real.exp ((eta ^ 2 - c * eta) * t) *
        (1 / Real.sqrt (4 * Real.pi * t) *
          Real.exp (-(x + (c - 2 * eta) * t - y) ^ 2 / (4 * t)) *
            Real.exp (eta * y)) := by
      rw [Real.exp_add, Real.exp_add]
      ring
 theorem sqrt_pi_mul_two_div_sqrt_four_pi_mul
    {t : ℝ} (ht : 0 < t) :
    Real.sqrt (Real.pi * t) *
        (2 / Real.sqrt (4 * Real.pi * t)) = 1 := by
  have hpit : 0 < Real.pi * t := by positivity
  have hs : 0 < Real.sqrt (Real.pi * t) := Real.sqrt_pos.mpr hpit
  have hs4 : Real.sqrt (4 * Real.pi * t) =
      2 * Real.sqrt (Real.pi * t) := by
    rw [show 4 * Real.pi * t = 4 * (Real.pi * t) by ring,
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
    norm_num
  rw [hs4]
  field_simp [ne_of_gt hs]
theorem weightedMovingHeatGradientMarkovKernel_measurable
    {t : ℝ} (ht : 0 < t) (eta c : ℝ) :
    Measurable
      (Function.uncurry
        (weightedMovingHeatGradientMarkovKernel eta c t)) := by
  unfold weightedMovingHeatGradientMarkovKernel Function.uncurry
  simp_rw [deriv_heatKernel ht]
  unfold heatKernel
  fun_prop
theorem weightedMovingHeatGradientMarkovKernel_nonneg
    (eta c t x y : ℝ) :
    0 ≤ weightedMovingHeatGradientMarkovKernel eta c t x y := by
  unfold weightedMovingHeatGradientMarkovKernel
  positivity
theorem weightedMovingHeatGradientMarkovKernel_row_integrable
    {t : ℝ} (ht : 0 < t) (eta c x : ℝ) :
    Integrable (weightedMovingHeatGradientMarkovKernel eta c t x) := by
  let a : ℝ := x + (c - 2 * eta) * t
  have h := heatKernel_deriv_abs_translated_integrable ht a
  refine (h.const_mul (Real.sqrt (Real.pi * t))).congr ?_
  exact Eventually.of_forall fun y => by
    unfold weightedMovingHeatGradientMarkovKernel
    change Real.sqrt (Real.pi * t) *
        |deriv (fun z : ℝ => heatKernel t (z - y)) a| =
      Real.sqrt (Real.pi * t) *
        |deriv (fun z : ℝ => heatKernel t z)
          (x + (c - 2 * eta) * t - y)|
    rw [deriv_heatKernel_translated_left ht a y]
    rw [deriv_heatKernel ht]
theorem weightedMovingHeatGradientMarkovKernel_row_mass
    {t : ℝ} (ht : 0 < t) (eta c x : ℝ) :
    ∫ y : ℝ, weightedMovingHeatGradientMarkovKernel eta c t x y = 1 := by
  unfold weightedMovingHeatGradientMarkovKernel
  rw [integral_const_mul]
  have h := heatKernel_deriv_abs_integral_translated ht
    (x + (c - 2 * eta) * t)
  have heq :
      (fun y : ℝ =>
        |deriv (fun z : ℝ => heatKernel t z)
          (x + (c - 2 * eta) * t - y)|) =
      fun y : ℝ =>
        |deriv (fun z : ℝ => heatKernel t (z - y))
          (x + (c - 2 * eta) * t)| := by
    funext y
    rw [deriv_heatKernel_translated_left ht,
      deriv_heatKernel ht]
  rw [heq, h]
  exact sqrt_pi_mul_two_div_sqrt_four_pi_mul ht
theorem weightedMovingHeatGradientMarkovKernel_col_integrable
    {t : ℝ} (ht : 0 < t) (eta c y : ℝ) :
    Integrable
      (fun x => weightedMovingHeatGradientMarkovKernel eta c t x y) := by
  let a : ℝ := y - (c - 2 * eta) * t
  have h := (heatKernel_deriv_abs_integrable ht).comp_add_right (-a)
  refine (h.const_mul (Real.sqrt (Real.pi * t))).congr ?_
  exact Eventually.of_forall fun x => by
    unfold weightedMovingHeatGradientMarkovKernel
    dsimp [a]
    ring_nf
theorem weightedMovingHeatGradientMarkovKernel_col_mass
    {t : ℝ} (ht : 0 < t) (eta c y : ℝ) :
    ∫ x : ℝ, weightedMovingHeatGradientMarkovKernel eta c t x y = 1 := by
  let a : ℝ := y - (c - 2 * eta) * t
  have htranslate := integral_add_right_eq_self
    (μ := (volume : Measure ℝ))
    (fun x : ℝ => |deriv (fun z : ℝ => heatKernel t z) x|) (-a)
  have hbase := heatKernel_deriv_abs_integral ht
  unfold weightedMovingHeatGradientMarkovKernel
  rw [integral_const_mul]
  have heq :
      (fun x : ℝ =>
        |deriv (fun z : ℝ => heatKernel t z)
          (x + (c - 2 * eta) * t - y)|) =
      fun x : ℝ =>
        |deriv (fun z : ℝ => heatKernel t z) (x + -a)| := by
    funext x
    congr 2
    dsimp [a]
    ring
  rw [heq, htranslate, hbase]
  exact sqrt_pi_mul_two_div_sqrt_four_pi_mul ht
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.PDE
open Chemotaxis.Paper1
open Filter MeasureTheory Set
noncomputable section
namespace Chemotaxis.Paper1
/-- The cap is increasing in its spatial argument when `eta` is nonnegative. -/
theorem capWeight_monotone_space {eta : ℝ} (heta : 0 ≤ eta) (R : ℝ) :
    Monotone (capWeight eta R) := by
  apply monotone_of_deriv_nonneg
  · intro z
    exact (capWeight_hasDerivAt eta R z).differentiableAt
  · intro z
    rw [capWeight_deriv_eq]
    exact div_nonneg
      (mul_nonneg (mul_nonneg (by norm_num) heta)
        (capWeight_pos eta R z).le)
      (by positivity)
/-- Uniform logarithmic-Lipschitz estimate for the logistic cap. -/
theorem capWeight_le_exp_abs_mul
    {eta : ℝ} (heta : 0 ≤ eta) (R x y : ℝ) :
    capWeight eta R x ≤
      Real.exp (2 * eta * |x - y|) * capWeight eta R y := by
  rcases le_total x y with hxy | hyx
  · have hmono : capWeight eta R x ≤ capWeight eta R y :=
      capWeight_monotone_space heta R hxy
    have hexp : 1 ≤ Real.exp (2 * eta * |x - y|) :=
      Real.one_le_exp (mul_nonneg (mul_nonneg (by norm_num) heta) (abs_nonneg _))
    calc
      capWeight eta R x ≤ capWeight eta R y := hmono
      _ ≤ Real.exp (2 * eta * |x - y|) * capWeight eta R y := by
        nlinarith [capWeight_pos eta R y]
  · have hden :
        1 + Real.exp (2 * eta * (y - R)) ≤
          1 + Real.exp (2 * eta * (x - R)) := by
      gcongr
    have hdiv :
        Real.exp (2 * eta * x) /
            (1 + Real.exp (2 * eta * (x - R))) ≤
          Real.exp (2 * eta * x) /
            (1 + Real.exp (2 * eta * (y - R))) :=
      div_le_div_of_nonneg_left (Real.exp_nonneg _)
        (by positivity) hden
    rw [abs_of_nonneg (sub_nonneg.mpr hyx)]
    unfold capWeight
    calc
      Real.exp (2 * eta * x) /
          (1 + Real.exp (2 * eta * (x - R))) ≤
        Real.exp (2 * eta * x) /
          (1 + Real.exp (2 * eta * (y - R))) := hdiv
      _ = Real.exp (2 * eta * (x - y)) *
          (Real.exp (2 * eta * y) /
            (1 + Real.exp (2 * eta * (y - R)))) := by
        rw [show Real.exp (2 * eta * x) =
            Real.exp (2 * eta * (x - y)) * Real.exp (2 * eta * y) by
          rw [← Real.exp_add]
          congr 1
          ring]
        ring
theorem capWeightSqrt_continuous (eta R : ℝ) :
    Continuous (capWeightSqrt eta R) := by
  unfold capWeightSqrt
  exact (capWeight_continuous eta R).sqrt
/-- The square-root cap ratio is bounded by `exp (eta * |x-y|)`, uniformly
in the cap radius `R`. -/
theorem capWeightSqrtRatio_le_exp_abs
    {eta : ℝ} (heta : 0 ≤ eta) (R x y : ℝ) :
    capWeightSqrtRatio eta R x y ≤ Real.exp (eta * |x - y|) := by
  unfold capWeightSqrtRatio
  rw [Real.sqrt_le_iff]
  constructor
  · positivity
  · have hcap := capWeight_le_exp_abs_mul heta R x y
    rw [div_le_iff₀ (capWeight_pos eta R y)]
    calc
      capWeight eta R x ≤
          Real.exp (2 * eta * |x - y|) * capWeight eta R y := hcap
      _ = Real.exp (eta * |x - y|) ^ 2 * capWeight eta R y := by
        rw [pow_two, ← Real.exp_add]
        congr 2
        ring
/-- Exponential tilting identity for the moving Gaussian kernel. -/
theorem weightedMovingHeat_tilt_kernel_identity
    {t : ℝ} (ht : 0 < t) (theta c x y : ℝ) :
    Real.exp (theta * (x - y)) * heatKernel t (x + c * t - y) =
      weightedMovingHeatGrowth theta c t *
        weightedMovingHeatMarkovKernel theta c t x y := by
  have h := weightedMovingHeat_conjugation_kernel_identity
    ht theta c x y
  have hexp : Real.exp (theta * (x - y)) =
      Real.exp (-theta * y) * Real.exp (theta * x) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc
    Real.exp (theta * (x - y)) * heatKernel t (x + c * t - y) =
        Real.exp (-theta * y) *
          (Real.exp (theta * x) * heatKernel t (x + c * t - y)) := by
      rw [hexp]
      ring
    _ = Real.exp (-theta * y) *
        (weightedMovingHeatGrowth theta c t *
          (weightedMovingHeatMarkovKernel theta c t x y *
            Real.exp (theta * y))) := by rw [h]
    _ = weightedMovingHeatGrowth theta c t *
        weightedMovingHeatMarkovKernel theta c t x y := by
      calc
        Real.exp (-theta * y) *
            (weightedMovingHeatGrowth theta c t *
              (weightedMovingHeatMarkovKernel theta c t x y *
                Real.exp (theta * y))) =
            (Real.exp (-theta * y) * Real.exp (theta * y)) *
              (weightedMovingHeatGrowth theta c t *
                weightedMovingHeatMarkovKernel theta c t x y) := by ring
        _ = weightedMovingHeatGrowth theta c t *
            weightedMovingHeatMarkovKernel theta c t x y := by
          rw [show Real.exp (-theta * y) * Real.exp (theta * y) = 1 by
        rw [← Real.exp_add]
        ring_nf
        exact Real.exp_zero]
          ring
theorem exp_mul_abs_le_add_exp
    {eta : ℝ} (_heta : 0 ≤ eta) (r : ℝ) :
    Real.exp (eta * |r|) ≤
      Real.exp (eta * r) + Real.exp (-eta * r) := by
  rcases le_total 0 r with hr | hr
  · rw [abs_of_nonneg hr]
    exact le_add_of_nonneg_right (Real.exp_nonneg _)
  · rw [abs_of_nonpos hr]
    have heq : eta * -r = -eta * r := by ring
    rw [heq]
    exact le_add_of_nonneg_left (Real.exp_nonneg _)
theorem capHeatSchurMass_pos (eta c t : ℝ) :
    0 < capHeatSchurMass eta c t := by
  unfold capHeatSchurMass weightedMovingHeatGrowth
  positivity
theorem capHeatSchurEnvelope_measurable (eta c t : ℝ) :
    Measurable (Function.uncurry (capHeatSchurEnvelope eta c t)) := by
  exact
    (measurable_const.mul
      (weightedMovingHeatMarkovKernel_measurable eta c t)).add
    (measurable_const.mul
      (weightedMovingHeatMarkovKernel_measurable (-eta) c t))
theorem capHeatSchurEnvelope_nonneg
    {t : ℝ} (ht : 0 < t) (eta c x y : ℝ) :
    0 ≤ capHeatSchurEnvelope eta c t x y := by
  unfold capHeatSchurEnvelope
  exact add_nonneg
    (mul_nonneg (Real.exp_nonneg _)
      (weightedMovingHeatMarkovKernel_nonneg ht eta c x y))
    (mul_nonneg (Real.exp_nonneg _)
      (weightedMovingHeatMarkovKernel_nonneg ht (-eta) c x y))
theorem capHeatSchurEnvelope_row_integrable
    {t : ℝ} (ht : 0 < t) (eta c x : ℝ) :
    Integrable (capHeatSchurEnvelope eta c t x) := by
  exact
    ((weightedMovingHeatMarkovKernel_row_integrable ht eta c x).const_mul
        (weightedMovingHeatGrowth eta c t)).add
      ((weightedMovingHeatMarkovKernel_row_integrable ht (-eta) c x).const_mul
        (weightedMovingHeatGrowth (-eta) c t))
theorem capHeatSchurEnvelope_col_integrable
    {t : ℝ} (ht : 0 < t) (eta c y : ℝ) :
    Integrable (fun x => capHeatSchurEnvelope eta c t x y) := by
  exact
    ((weightedMovingHeatMarkovKernel_col_integrable ht eta c y).const_mul
        (weightedMovingHeatGrowth eta c t)).add
      ((weightedMovingHeatMarkovKernel_col_integrable ht (-eta) c y).const_mul
        (weightedMovingHeatGrowth (-eta) c t))
theorem capHeatSchurEnvelope_row_mass
    {t : ℝ} (ht : 0 < t) (eta c x : ℝ) :
    ∫ y : ℝ, capHeatSchurEnvelope eta c t x y =
      capHeatSchurMass eta c t := by
  unfold capHeatSchurEnvelope capHeatSchurMass
  rw [integral_add
      ((weightedMovingHeatMarkovKernel_row_integrable ht eta c x).const_mul _)
      ((weightedMovingHeatMarkovKernel_row_integrable ht (-eta) c x).const_mul _),
    integral_const_mul, integral_const_mul,
    weightedMovingHeatMarkovKernel_row_mass ht,
    weightedMovingHeatMarkovKernel_row_mass ht]
  ring
theorem capHeatSchurEnvelope_col_mass
    {t : ℝ} (ht : 0 < t) (eta c y : ℝ) :
    ∫ x : ℝ, capHeatSchurEnvelope eta c t x y =
      capHeatSchurMass eta c t := by
  unfold capHeatSchurEnvelope capHeatSchurMass
  rw [integral_add
      ((weightedMovingHeatMarkovKernel_col_integrable ht eta c y).const_mul _)
      ((weightedMovingHeatMarkovKernel_col_integrable ht (-eta) c y).const_mul _),
    integral_const_mul, integral_const_mul,
    weightedMovingHeatMarkovKernel_col_mass ht,
    weightedMovingHeatMarkovKernel_col_mass ht]
  ring
/-- The cap-conjugated heat kernel is pointwise dominated by a kernel whose
row and column masses are independent of `R`. -/
theorem capWeightSqrtRatio_mul_movingHeat_le_envelope
    {eta t : ℝ} (heta : 0 ≤ eta) (ht : 0 < t)
    (R c x y : ℝ) :
    capWeightSqrtRatio eta R x y * heatKernel t (x + c * t - y) ≤
      capHeatSchurEnvelope eta c t x y := by
  have hheat : 0 ≤ heatKernel t (x + c * t - y) :=
    heatKernel_nonneg ht _
  calc
    capWeightSqrtRatio eta R x y * heatKernel t (x + c * t - y) ≤
        Real.exp (eta * |x - y|) * heatKernel t (x + c * t - y) :=
      mul_le_mul_of_nonneg_right
        (capWeightSqrtRatio_le_exp_abs heta R x y) hheat
    _ ≤ (Real.exp (eta * (x - y)) + Real.exp (-eta * (x - y))) *
        heatKernel t (x + c * t - y) :=
      mul_le_mul_of_nonneg_right (exp_mul_abs_le_add_exp heta (x - y)) hheat
    _ = capHeatSchurEnvelope eta c t x y := by
      rw [add_mul,
        weightedMovingHeat_tilt_kernel_identity ht eta c x y,
        weightedMovingHeat_tilt_kernel_identity ht (-eta) c x y]
      rfl
/-- Differentiating the tilted heat identity introduces the zero-order
conjugation term. -/
theorem weightedMovingHeat_tilt_deriv_kernel_identity
    {t : ℝ} (ht : 0 < t) (theta c x y : ℝ) :
    Real.exp (theta * (x - y)) *
        deriv (fun z : ℝ => heatKernel t z) (x + c * t - y) =
      weightedMovingHeatGrowth theta c t *
        (deriv (fun z : ℝ => heatKernel t z)
            (x + (c - 2 * theta) * t - y) -
          theta * heatKernel t (x + (c - 2 * theta) * t - y)) := by
  have htilt := weightedMovingHeat_tilt_kernel_identity
    ht theta c x y
  rw [deriv_heatKernel ht, deriv_heatKernel ht]
  calc
    Real.exp (theta * (x - y)) *
        (-( (x + c * t - y) / (2 * t)) *
          heatKernel t (x + c * t - y)) =
      (-( (x + c * t - y) / (2 * t))) *
        (Real.exp (theta * (x - y)) *
          heatKernel t (x + c * t - y)) := by ring
    _ = (-( (x + c * t - y) / (2 * t))) *
        (weightedMovingHeatGrowth theta c t *
          weightedMovingHeatMarkovKernel theta c t x y) := by rw [htilt]
    _ = weightedMovingHeatGrowth theta c t *
        (-( (x + (c - 2 * theta) * t - y) / (2 * t)) *
            heatKernel t (x + (c - 2 * theta) * t - y) -
          theta * heatKernel t (x + (c - 2 * theta) * t - y)) := by
      unfold weightedMovingHeatMarkovKernel
      field_simp [ne_of_gt ht]
      ring
/-- Absolute-value consequence of the differentiated tilt identity. -/
theorem weightedMovingHeat_tilt_deriv_abs_le
    {t : ℝ} (ht : 0 < t) (theta c x y : ℝ) :
    Real.exp (theta * (x - y)) *
        |deriv (fun z : ℝ => heatKernel t z) (x + c * t - y)| ≤
      weightedMovingHeatGrowth theta c t *
        (|deriv (fun z : ℝ => heatKernel t z)
            (x + (c - 2 * theta) * t - y)| +
          |theta| * heatKernel t (x + (c - 2 * theta) * t - y)) := by
  have hid := weightedMovingHeat_tilt_deriv_kernel_identity
    ht theta c x y
  have hgrowth : 0 ≤ weightedMovingHeatGrowth theta c t :=
    Real.exp_nonneg _
  have hheat : 0 ≤ heatKernel t
      (x + (c - 2 * theta) * t - y) := heatKernel_nonneg ht _
  calc
    Real.exp (theta * (x - y)) *
        |deriv (fun z : ℝ => heatKernel t z) (x + c * t - y)| =
      |Real.exp (theta * (x - y)) *
        deriv (fun z : ℝ => heatKernel t z) (x + c * t - y)| := by
        rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    _ = weightedMovingHeatGrowth theta c t *
        |deriv (fun z : ℝ => heatKernel t z)
            (x + (c - 2 * theta) * t - y) -
          theta * heatKernel t (x + (c - 2 * theta) * t - y)| := by
        rw [hid, abs_mul, abs_of_nonneg hgrowth]
    _ ≤ weightedMovingHeatGrowth theta c t *
        (|deriv (fun z : ℝ => heatKernel t z)
            (x + (c - 2 * theta) * t - y)| +
          |theta| * heatKernel t (x + (c - 2 * theta) * t - y)) := by
      apply mul_le_mul_of_nonneg_left _ hgrowth
      calc
        |deriv (fun z : ℝ => heatKernel t z)
            (x + (c - 2 * theta) * t - y) -
          theta * heatKernel t (x + (c - 2 * theta) * t - y)| ≤
            |deriv (fun z : ℝ => heatKernel t z)
              (x + (c - 2 * theta) * t - y)| +
            |theta * heatKernel t
              (x + (c - 2 * theta) * t - y)| := abs_sub _ _
        _ = |deriv (fun z : ℝ => heatKernel t z)
              (x + (c - 2 * theta) * t - y)| +
            |theta| * heatKernel t
              (x + (c - 2 * theta) * t - y) := by
          rw [abs_mul, abs_of_nonneg hheat]
theorem weightedMovingHeatGradientMarkovKernel_div_sqrt
    {t : ℝ} (ht : 0 < t) (theta c x y : ℝ) :
    weightedMovingHeatGradientMarkovKernel theta c t x y /
        Real.sqrt (Real.pi * t) =
      |deriv (fun z : ℝ => heatKernel t z)
        (x + (c - 2 * theta) * t - y)| := by
  unfold weightedMovingHeatGradientMarkovKernel
  field_simp [ne_of_gt (Real.sqrt_pos.mpr (by positivity : 0 < Real.pi * t))]
theorem tiltedHeatGradientSchurKernel_eq
    {t : ℝ} (ht : 0 < t) (theta rho c x y : ℝ) :
    tiltedHeatGradientSchurKernel theta rho c t x y =
      weightedMovingHeatGrowth theta c t *
        (|deriv (fun z : ℝ => heatKernel t z)
            (x + (c - 2 * theta) * t - y)| +
          rho * heatKernel t (x + (c - 2 * theta) * t - y)) := by
  unfold tiltedHeatGradientSchurKernel weightedMovingHeatMarkovKernel
  rw [weightedMovingHeatGradientMarkovKernel_div_sqrt ht]
theorem tiltedHeatGradientSchurKernel_measurable
    {t : ℝ} (ht : 0 < t) (theta rho c : ℝ) :
    Measurable
      (Function.uncurry (tiltedHeatGradientSchurKernel theta rho c t)) := by
  unfold tiltedHeatGradientSchurKernel Function.uncurry
  have hgrad := weightedMovingHeatGradientMarkovKernel_measurable ht theta c
  have hheat := weightedMovingHeatMarkovKernel_measurable theta c t
  exact measurable_const.mul
    ((hgrad.div_const _).add (measurable_const.mul hheat))
theorem tiltedHeatGradientSchurKernel_nonneg
    {t : ℝ} (ht : 0 < t) {rho : ℝ} (hrho : 0 ≤ rho)
    (theta c x y : ℝ) :
    0 ≤ tiltedHeatGradientSchurKernel theta rho c t x y := by
  unfold tiltedHeatGradientSchurKernel
  exact mul_nonneg (Real.exp_nonneg _)
    (add_nonneg
      (div_nonneg
        (weightedMovingHeatGradientMarkovKernel_nonneg theta c t x y)
        (Real.sqrt_nonneg _))
      (mul_nonneg hrho
        (weightedMovingHeatMarkovKernel_nonneg ht theta c x y)))
theorem tiltedHeatGradientSchurKernel_row_integrable
    {t : ℝ} (ht : 0 < t) (theta rho c x : ℝ) :
    Integrable (tiltedHeatGradientSchurKernel theta rho c t x) := by
  unfold tiltedHeatGradientSchurKernel
  exact
    (((weightedMovingHeatGradientMarkovKernel_row_integrable ht theta c x).div_const _).add
      ((weightedMovingHeatMarkovKernel_row_integrable ht theta c x).const_mul rho)).const_mul _
theorem tiltedHeatGradientSchurKernel_col_integrable
    {t : ℝ} (ht : 0 < t) (theta rho c y : ℝ) :
    Integrable (fun x => tiltedHeatGradientSchurKernel theta rho c t x y) := by
  unfold tiltedHeatGradientSchurKernel
  exact
    (((weightedMovingHeatGradientMarkovKernel_col_integrable ht theta c y).div_const _).add
      ((weightedMovingHeatMarkovKernel_col_integrable ht theta c y).const_mul rho)).const_mul _
theorem tiltedHeatGradientSchurKernel_row_mass
    {t : ℝ} (ht : 0 < t) (theta rho c x : ℝ) :
    ∫ y : ℝ, tiltedHeatGradientSchurKernel theta rho c t x y =
      tiltedHeatGradientSchurMass theta rho c t := by
  have hgrad :=
    (weightedMovingHeatGradientMarkovKernel_row_integrable ht theta c x).div_const
      (Real.sqrt (Real.pi * t))
  have hheat :=
    (weightedMovingHeatMarkovKernel_row_integrable ht theta c x).const_mul rho
  unfold tiltedHeatGradientSchurKernel tiltedHeatGradientSchurMass
  rw [integral_const_mul, integral_add hgrad hheat,
    integral_div, integral_const_mul,
    weightedMovingHeatGradientMarkovKernel_row_mass ht,
    weightedMovingHeatMarkovKernel_row_mass ht]
  ring
theorem tiltedHeatGradientSchurKernel_col_mass
    {t : ℝ} (ht : 0 < t) (theta rho c y : ℝ) :
    ∫ x : ℝ, tiltedHeatGradientSchurKernel theta rho c t x y =
      tiltedHeatGradientSchurMass theta rho c t := by
  have hgrad :=
    (weightedMovingHeatGradientMarkovKernel_col_integrable ht theta c y).div_const
      (Real.sqrt (Real.pi * t))
  have hheat :=
    (weightedMovingHeatMarkovKernel_col_integrable ht theta c y).const_mul rho
  unfold tiltedHeatGradientSchurKernel tiltedHeatGradientSchurMass
  rw [integral_const_mul, integral_add hgrad hheat,
    integral_div, integral_const_mul,
    weightedMovingHeatGradientMarkovKernel_col_mass ht,
    weightedMovingHeatMarkovKernel_col_mass ht]
  ring
theorem tiltedHeatGradientSchurMass_pos
    {t : ℝ} (ht : 0 < t) {rho : ℝ} (hrho : 0 ≤ rho)
    (theta c : ℝ) :
    0 < tiltedHeatGradientSchurMass theta rho c t := by
  unfold tiltedHeatGradientSchurMass weightedMovingHeatGrowth
  have hs : 0 < Real.sqrt (Real.pi * t) := Real.sqrt_pos.mpr (by positivity)
  positivity
theorem capHeatGradientSchurMass_pos
    {t : ℝ} (ht : 0 < t) {eta : ℝ} (heta : 0 ≤ eta) (c : ℝ) :
    0 < capHeatGradientSchurMass eta c t := by
  unfold capHeatGradientSchurMass
  exact add_pos
    (tiltedHeatGradientSchurMass_pos ht heta eta c)
    (tiltedHeatGradientSchurMass_pos ht heta (-eta) c)
theorem capHeatGradientSchurEnvelope_measurable
    {t : ℝ} (ht : 0 < t) (eta c : ℝ) :
    Measurable
      (Function.uncurry (capHeatGradientSchurEnvelope eta c t)) :=
  (tiltedHeatGradientSchurKernel_measurable ht eta eta c).add
    (tiltedHeatGradientSchurKernel_measurable ht (-eta) eta c)
theorem capHeatGradientSchurEnvelope_nonneg
    {t : ℝ} (ht : 0 < t) {eta : ℝ} (heta : 0 ≤ eta)
    (c x y : ℝ) :
    0 ≤ capHeatGradientSchurEnvelope eta c t x y := by
  unfold capHeatGradientSchurEnvelope
  exact add_nonneg
    (tiltedHeatGradientSchurKernel_nonneg ht heta eta c x y)
    (tiltedHeatGradientSchurKernel_nonneg ht heta (-eta) c x y)
theorem capHeatGradientSchurEnvelope_row_integrable
    {t : ℝ} (ht : 0 < t) (eta c x : ℝ) :
    Integrable (capHeatGradientSchurEnvelope eta c t x) :=
  (tiltedHeatGradientSchurKernel_row_integrable ht eta eta c x).add
    (tiltedHeatGradientSchurKernel_row_integrable ht (-eta) eta c x)
theorem capHeatGradientSchurEnvelope_col_integrable
    {t : ℝ} (ht : 0 < t) (eta c y : ℝ) :
    Integrable (fun x => capHeatGradientSchurEnvelope eta c t x y) :=
  (tiltedHeatGradientSchurKernel_col_integrable ht eta eta c y).add
    (tiltedHeatGradientSchurKernel_col_integrable ht (-eta) eta c y)
theorem capHeatGradientSchurEnvelope_row_mass
    {t : ℝ} (ht : 0 < t) (eta c x : ℝ) :
    ∫ y : ℝ, capHeatGradientSchurEnvelope eta c t x y =
      capHeatGradientSchurMass eta c t := by
  unfold capHeatGradientSchurEnvelope capHeatGradientSchurMass
  rw [integral_add
      (tiltedHeatGradientSchurKernel_row_integrable ht eta eta c x)
      (tiltedHeatGradientSchurKernel_row_integrable ht (-eta) eta c x),
    tiltedHeatGradientSchurKernel_row_mass ht,
    tiltedHeatGradientSchurKernel_row_mass ht]
theorem capHeatGradientSchurEnvelope_col_mass
    {t : ℝ} (ht : 0 < t) (eta c y : ℝ) :
    ∫ x : ℝ, capHeatGradientSchurEnvelope eta c t x y =
      capHeatGradientSchurMass eta c t := by
  unfold capHeatGradientSchurEnvelope capHeatGradientSchurMass
  rw [integral_add
      (tiltedHeatGradientSchurKernel_col_integrable ht eta eta c y)
      (tiltedHeatGradientSchurKernel_col_integrable ht (-eta) eta c y),
    tiltedHeatGradientSchurKernel_col_mass ht,
    tiltedHeatGradientSchurKernel_col_mass ht]
/-- R-uniform pointwise envelope for the cap-conjugated moving heat
gradient.  The `eta * heat` terms are essential: they are the zero-order
terms produced by differentiating the exponential tilts. -/
theorem capWeightSqrtRatio_mul_movingHeatGradient_le_envelope
    {eta t : ℝ} (heta : 0 ≤ eta) (ht : 0 < t)
    (R c x y : ℝ) :
    capWeightSqrtRatio eta R x y *
        |deriv (fun z : ℝ => heatKernel t z) (x + c * t - y)| ≤
      capHeatGradientSchurEnvelope eta c t x y := by
  have hderiv : 0 ≤
      |deriv (fun z : ℝ => heatKernel t z) (x + c * t - y)| :=
    abs_nonneg _
  calc
    capWeightSqrtRatio eta R x y *
        |deriv (fun z : ℝ => heatKernel t z) (x + c * t - y)| ≤
      Real.exp (eta * |x - y|) *
        |deriv (fun z : ℝ => heatKernel t z) (x + c * t - y)| :=
      mul_le_mul_of_nonneg_right
        (capWeightSqrtRatio_le_exp_abs heta R x y) hderiv
    _ ≤ (Real.exp (eta * (x - y)) + Real.exp (-eta * (x - y))) *
        |deriv (fun z : ℝ => heatKernel t z) (x + c * t - y)| :=
      mul_le_mul_of_nonneg_right (exp_mul_abs_le_add_exp heta (x - y)) hderiv
    _ = Real.exp (eta * (x - y)) *
          |deriv (fun z : ℝ => heatKernel t z) (x + c * t - y)| +
        Real.exp (-eta * (x - y)) *
          |deriv (fun z : ℝ => heatKernel t z) (x + c * t - y)| := by ring
    _ ≤ tiltedHeatGradientSchurKernel eta eta c t x y +
        tiltedHeatGradientSchurKernel (-eta) eta c t x y := by
      apply add_le_add
      · calc
          Real.exp (eta * (x - y)) *
              |deriv (fun z : ℝ => heatKernel t z) (x + c * t - y)| ≤
            weightedMovingHeatGrowth eta c t *
              (|deriv (fun z : ℝ => heatKernel t z)
                  (x + (c - 2 * eta) * t - y)| +
                |eta| * heatKernel t
                  (x + (c - 2 * eta) * t - y)) :=
            weightedMovingHeat_tilt_deriv_abs_le ht eta c x y
          _ = tiltedHeatGradientSchurKernel eta eta c t x y := by
            rw [tiltedHeatGradientSchurKernel_eq ht, abs_of_nonneg heta]
      · calc
          Real.exp (-eta * (x - y)) *
              |deriv (fun z : ℝ => heatKernel t z) (x + c * t - y)| ≤
            weightedMovingHeatGrowth (-eta) c t *
              (|deriv (fun z : ℝ => heatKernel t z)
                  (x + (c - 2 * (-eta)) * t - y)| +
                |-eta| * heatKernel t
                  (x + (c - 2 * (-eta)) * t - y)) :=
            weightedMovingHeat_tilt_deriv_abs_le ht (-eta) c x y
          _ = tiltedHeatGradientSchurKernel (-eta) eta c t x y := by
            rw [tiltedHeatGradientSchurKernel_eq ht, abs_neg,
              abs_of_nonneg heta]
    _ = capHeatGradientSchurEnvelope eta c t x y := rfl
 theorem capWeightSqrt_div_continuous (eta R : ℝ) :
    Continuous (fun z : ℝ × ℝ =>
      capWeightSqrt eta R z.1 / capWeightSqrt eta R z.2) := by
  apply Continuous.div₀
  · exact (capWeightSqrt_continuous eta R).comp continuous_fst
  · exact (capWeightSqrt_continuous eta R).comp continuous_snd
  · intro z
    exact ne_of_gt (capWeightSqrt_pos eta R z.2)
theorem capMovingHeatKernel_measurable (eta R c t : ℝ) :
    Measurable (Function.uncurry (capMovingHeatKernel eta R c t)) := by
  have hratio := (capWeightSqrt_div_continuous eta R).measurable
  have hheat : Measurable (fun z : ℝ × ℝ =>
      heatKernel t (z.1 + c * t - z.2)) := by
    unfold heatKernel
    fun_prop
  exact hratio.mul hheat
theorem capMovingHeatKernel_nonneg
    {t : ℝ} (ht : 0 < t) (eta R c x y : ℝ) :
    0 ≤ capMovingHeatKernel eta R c t x y := by
  unfold capMovingHeatKernel
  exact mul_nonneg
    (div_nonneg (capWeightSqrt_pos eta R x).le
      (capWeightSqrt_pos eta R y).le)
    (heatKernel_nonneg ht _)
theorem capMovingHeatKernel_le_envelope
    {eta t : ℝ} (heta : 0 ≤ eta) (ht : 0 < t)
    (R c x y : ℝ) :
    capMovingHeatKernel eta R c t x y ≤
      capHeatSchurEnvelope eta c t x y := by
  unfold capMovingHeatKernel
  rw [← show capWeightSqrtRatio eta R x y =
      capWeightSqrt eta R x / capWeightSqrt eta R y by
    unfold capWeightSqrtRatio capWeightSqrt
    rw [Real.sqrt_div (capWeight_pos eta R x).le]]
  exact capWeightSqrtRatio_mul_movingHeat_le_envelope heta ht R c x y
theorem capMovingHeatGradientKernel_measurable
    {t : ℝ} (ht : 0 < t) (eta R c : ℝ) :
    Measurable
      (Function.uncurry (capMovingHeatGradientKernel eta R c t)) := by
  have hratio := (capWeightSqrt_div_continuous eta R).measurable
  have hderiv : Measurable (fun z : ℝ × ℝ =>
      deriv (fun w : ℝ => heatKernel t w) (z.1 + c * t - z.2)) := by
    simp_rw [deriv_heatKernel ht]
    unfold heatKernel
    fun_prop
  exact hratio.mul hderiv
theorem capMovingHeatGradientAbsKernel_measurable
    {t : ℝ} (ht : 0 < t) (eta R c : ℝ) :
    Measurable
      (Function.uncurry (capMovingHeatGradientAbsKernel eta R c t)) := by
  have hratio := (capWeightSqrt_div_continuous eta R).measurable
  have hderiv : Measurable (fun z : ℝ × ℝ =>
      |deriv (fun w : ℝ => heatKernel t w) (z.1 + c * t - z.2)|) := by
    simp_rw [deriv_heatKernel ht]
    unfold heatKernel
    fun_prop
  exact hratio.mul hderiv
theorem capMovingHeatGradientAbsKernel_nonneg
    (eta R c t x y : ℝ) :
    0 ≤ capMovingHeatGradientAbsKernel eta R c t x y := by
  unfold capMovingHeatGradientAbsKernel
  exact mul_nonneg
    (div_nonneg (capWeightSqrt_pos eta R x).le
      (capWeightSqrt_pos eta R y).le)
    (abs_nonneg _)
theorem capMovingHeatGradientKernel_abs
    (eta R c t x y : ℝ) :
    |capMovingHeatGradientKernel eta R c t x y| =
      capMovingHeatGradientAbsKernel eta R c t x y := by
  unfold capMovingHeatGradientKernel capMovingHeatGradientAbsKernel
  rw [abs_mul, abs_of_nonneg (div_nonneg
    (capWeightSqrt_pos eta R x).le (capWeightSqrt_pos eta R y).le)]
theorem capMovingHeatGradientAbsKernel_le_envelope
    {eta t : ℝ} (heta : 0 ≤ eta) (ht : 0 < t)
    (R c x y : ℝ) :
    capMovingHeatGradientAbsKernel eta R c t x y ≤
      capHeatGradientSchurEnvelope eta c t x y := by
  unfold capMovingHeatGradientAbsKernel
  rw [← show capWeightSqrtRatio eta R x y =
      capWeightSqrt eta R x / capWeightSqrt eta R y by
    unfold capWeightSqrtRatio capWeightSqrt
    rw [Real.sqrt_div (capWeight_pos eta R x).le]]
  exact capWeightSqrtRatio_mul_movingHeatGradient_le_envelope
    heta ht R c x y
theorem capWeightSqrt_mul_movingFrameHeatOp_eq
    {t : ℝ} (_ht : 0 < t) (eta R c : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    capWeightSqrt eta R x * movingFrameHeatOp c t f x =
      Real.exp (-t) *
        ∫ y : ℝ, capMovingHeatKernel eta R c t x y *
          (capWeightSqrt eta R y * f y) := by
  unfold movingFrameHeatOp wholeLineCauchyHeatOp
    modifiedSemigroup heatSemigroup
  rw [show capWeightSqrt eta R x *
      (Real.exp (-t) * ∫ y : ℝ, heatKernel t (x + c * t - y) * f y) =
    Real.exp (-t) * (capWeightSqrt eta R x *
      ∫ y : ℝ, heatKernel t (x + c * t - y) * f y) by ring]
  congr 1
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  unfold capMovingHeatKernel
  field_simp [ne_of_gt (capWeightSqrt_pos eta R y)]
theorem capWeightSqrt_mul_movingFrameHeatGradOp_eq
    {t : ℝ} (ht : 0 < t) (eta R c : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    capWeightSqrt eta R x * movingFrameHeatGradOp c t f x =
      Real.exp (-t) *
        ∫ y : ℝ, capMovingHeatGradientKernel eta R c t x y *
          (capWeightSqrt eta R y * f y) := by
  unfold movingFrameHeatGradOp wholeLineCauchyHeatGradOp
  rw [← integral_const_mul]
  calc
    (∫ y : ℝ, capWeightSqrt eta R x *
        (Real.exp (-t) *
          (deriv (fun z : ℝ => heatKernel t (z - y)) (x + c * t) * f y))) =
      ∫ y : ℝ, Real.exp (-t) *
        (capMovingHeatGradientKernel eta R c t x y *
          (capWeightSqrt eta R y * f y)) := by
        apply integral_congr_ae
        filter_upwards with y
        rw [deriv_heatKernel_translated_left ht]
        unfold capMovingHeatGradientKernel
        rw [deriv_heatKernel ht]
        field_simp [ne_of_gt (capWeightSqrt_pos eta R y)]
    _ = Real.exp (-t) *
        ∫ y : ℝ, capMovingHeatGradientKernel eta R c t x y *
          (capWeightSqrt eta R y * f y) := by
      rw [integral_const_mul]
/-- Actual moving heat operator estimate in the cap-weighted raw space. -/
theorem capWeight_movingFrameHeatOp_l2_bounded
    {eta t : ℝ} (heta : 0 ≤ eta) (ht : 0 < t)
    (R c : ℝ) {f : ℝ → ℝ} (hf : Measurable f)
    (hcap : Integrable (fun y => capWeight eta R y * |f y| ^ 2)) :
    Integrable (fun x => capWeight eta R x *
        |movingFrameHeatOp c t f x| ^ 2) ∧
      (∫ x : ℝ, capWeight eta R x *
          |movingFrameHeatOp c t f x| ^ 2) ≤
        (Real.exp (-t) * capHeatSchurMass eta c t) ^ 2 *
          ∫ y : ℝ, capWeight eta R y * |f y| ^ 2 := by
  let q : ℝ → ℝ := fun y => capWeightSqrt eta R y * f y
  have hq_meas : Measurable q :=
    (capWeightSqrt_continuous eta R).measurable.mul hf
  have hq_sq : Integrable (fun y => q y ^ 2) := by
    refine hcap.congr (Eventually.of_forall fun y => ?_)
    change capWeight eta R y * |f y| ^ 2 =
      (capWeightSqrt eta R y * f y) ^ 2
    exact (capWeightSqrt_mul_sq_eq eta R y (f y)).symm
  have hk := absKernel_l2_contraction_of_dominated_envelope
    (capMovingHeatKernel eta R c t) (capMovingHeatKernel eta R c t)
    (capHeatSchurEnvelope eta c t) q (capHeatSchurMass eta c t)
    (capHeatSchurMass_pos eta c t).le
    (capMovingHeatKernel_measurable eta R c t)
    (capMovingHeatKernel_measurable eta R c t)
    (capMovingHeatKernel_nonneg ht eta R c)
    (fun x y => abs_of_nonneg (capMovingHeatKernel_nonneg ht eta R c x y))
    (capMovingHeatKernel_le_envelope heta ht R c)
    (capHeatSchurEnvelope_measurable eta c t)
    (capHeatSchurEnvelope_nonneg ht eta c)
    (capHeatSchurEnvelope_row_integrable ht eta c)
    (capHeatSchurEnvelope_row_mass ht eta c)
    (capHeatSchurEnvelope_col_integrable ht eta c)
    (capHeatSchurEnvelope_col_mass ht eta c)
    hq_meas hq_sq
  let S : ℝ → ℝ := fun x =>
    ∫ y : ℝ, capMovingHeatKernel eta R c t x y * q y
  have hpoint : ∀ x, capWeight eta R x *
      |movingFrameHeatOp c t f x| ^ 2 =
        Real.exp (-t) ^ 2 * S x ^ 2 := by
    intro x
    rw [← capWeightSqrt_mul_sq_eq eta R x
      (movingFrameHeatOp c t f x),
      capWeightSqrt_mul_movingFrameHeatOp_eq ht]
    dsimp [S, q]
    ring
  have hout : Integrable (fun x => capWeight eta R x *
      |movingFrameHeatOp c t f x| ^ 2) := by
    refine (hk.1.const_mul (Real.exp (-t) ^ 2)).congr
      (Eventually.of_forall fun x => ?_)
    change Real.exp (-t) ^ 2 * S x ^ 2 =
      capWeight eta R x * |movingFrameHeatOp c t f x| ^ 2
    exact (hpoint x).symm
  refine ⟨hout, ?_⟩
  calc
    (∫ x : ℝ, capWeight eta R x *
        |movingFrameHeatOp c t f x| ^ 2) =
      Real.exp (-t) ^ 2 * ∫ x : ℝ, S x ^ 2 := by
        simp_rw [hpoint]
        rw [integral_const_mul]
    _ ≤ Real.exp (-t) ^ 2 *
        (capHeatSchurMass eta c t ^ 2 * ∫ y : ℝ, q y ^ 2) :=
      mul_le_mul_of_nonneg_left hk.2 (sq_nonneg _)
    _ = (Real.exp (-t) * capHeatSchurMass eta c t) ^ 2 *
        ∫ y : ℝ, capWeight eta R y * |f y| ^ 2 := by
      have hqeq : (∫ y : ℝ, q y ^ 2) =
          ∫ y : ℝ, capWeight eta R y * |f y| ^ 2 := by
        apply integral_congr_ae
        filter_upwards with y
        exact capWeightSqrt_mul_sq_eq eta R y (f y)
      rw [hqeq]
      ring
/-- Actual moving heat-gradient estimate in the cap-weighted raw space. -/
theorem capWeight_movingFrameHeatGradOp_l2_bounded
    {eta t : ℝ} (heta : 0 ≤ eta) (ht : 0 < t)
    (R c : ℝ) {f : ℝ → ℝ} (hf : Measurable f)
    (hcap : Integrable (fun y => capWeight eta R y * |f y| ^ 2)) :
    Integrable (fun x => capWeight eta R x *
        |movingFrameHeatGradOp c t f x| ^ 2) ∧
      (∫ x : ℝ, capWeight eta R x *
          |movingFrameHeatGradOp c t f x| ^ 2) ≤
        (Real.exp (-t) * capHeatGradientSchurMass eta c t) ^ 2 *
          ∫ y : ℝ, capWeight eta R y * |f y| ^ 2 := by
  let q : ℝ → ℝ := fun y => capWeightSqrt eta R y * f y
  have hq_meas : Measurable q :=
    (capWeightSqrt_continuous eta R).measurable.mul hf
  have hq_sq : Integrable (fun y => q y ^ 2) := by
    refine hcap.congr (Eventually.of_forall fun y => ?_)
    change capWeight eta R y * |f y| ^ 2 =
      (capWeightSqrt eta R y * f y) ^ 2
    exact (capWeightSqrt_mul_sq_eq eta R y (f y)).symm
  have hk := absKernel_l2_contraction_of_dominated_envelope
    (capMovingHeatGradientKernel eta R c t)
    (capMovingHeatGradientAbsKernel eta R c t)
    (capHeatGradientSchurEnvelope eta c t) q
    (capHeatGradientSchurMass eta c t)
    (capHeatGradientSchurMass_pos ht heta c).le
    (capMovingHeatGradientKernel_measurable ht eta R c)
    (capMovingHeatGradientAbsKernel_measurable ht eta R c)
    (capMovingHeatGradientAbsKernel_nonneg eta R c t)
    (capMovingHeatGradientKernel_abs eta R c t)
    (capMovingHeatGradientAbsKernel_le_envelope heta ht R c)
    (capHeatGradientSchurEnvelope_measurable ht eta c)
    (capHeatGradientSchurEnvelope_nonneg ht heta c)
    (capHeatGradientSchurEnvelope_row_integrable ht eta c)
    (capHeatGradientSchurEnvelope_row_mass ht eta c)
    (capHeatGradientSchurEnvelope_col_integrable ht eta c)
    (capHeatGradientSchurEnvelope_col_mass ht eta c)
    hq_meas hq_sq
  let S : ℝ → ℝ := fun x =>
    ∫ y : ℝ, capMovingHeatGradientKernel eta R c t x y * q y
  have hpoint : ∀ x, capWeight eta R x *
      |movingFrameHeatGradOp c t f x| ^ 2 =
        Real.exp (-t) ^ 2 * S x ^ 2 := by
    intro x
    rw [← capWeightSqrt_mul_sq_eq eta R x
      (movingFrameHeatGradOp c t f x),
      capWeightSqrt_mul_movingFrameHeatGradOp_eq ht]
    dsimp [S, q]
    ring
  have hout : Integrable (fun x => capWeight eta R x *
      |movingFrameHeatGradOp c t f x| ^ 2) := by
    refine (hk.1.const_mul (Real.exp (-t) ^ 2)).congr
      (Eventually.of_forall fun x => ?_)
    change Real.exp (-t) ^ 2 * S x ^ 2 =
      capWeight eta R x * |movingFrameHeatGradOp c t f x| ^ 2
    exact (hpoint x).symm
  refine ⟨hout, ?_⟩
  calc
    (∫ x : ℝ, capWeight eta R x *
        |movingFrameHeatGradOp c t f x| ^ 2) =
      Real.exp (-t) ^ 2 * ∫ x : ℝ, S x ^ 2 := by
        simp_rw [hpoint]
        rw [integral_const_mul]
    _ ≤ Real.exp (-t) ^ 2 *
        (capHeatGradientSchurMass eta c t ^ 2 * ∫ y : ℝ, q y ^ 2) :=
      mul_le_mul_of_nonneg_left hk.2 (sq_nonneg _)
    _ = (Real.exp (-t) * capHeatGradientSchurMass eta c t) ^ 2 *
        ∫ y : ℝ, capWeight eta R y * |f y| ^ 2 := by
      have hqeq : (∫ y : ℝ, q y ^ 2) =
          ∫ y : ℝ, capWeight eta R y * |f y| ^ 2 := by
        apply integral_congr_ae
        filter_upwards with y
        exact capWeightSqrt_mul_sq_eq eta R y (f y)
      rw [hqeq]
      ring
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.PDE
open Chemotaxis.Paper1
open Filter Topology MeasureTheory Real Set
open scoped Topology Interval
open intervalIntegral
noncomputable section
namespace Chemotaxis.Paper1
/-- Arbitrary spatial translation version of the same heat-convolution
identity. -/
theorem wholeLineCauchyHeatOp_eval_shift_eq_input_shift
    (t d : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    wholeLineCauchyHeatOp t f (x + d) =
      wholeLineCauchyHeatOp t (fun y => f (y + d)) x := by
  unfold wholeLineCauchyHeatOp modifiedSemigroup heatSemigroup
  congr 1
  let g : ℝ → ℝ := fun y => heatKernel t (x + d - y) * f y
  have hshift := integral_add_right_eq_self (μ := volume) g d
  rw [show (∫ y : ℝ, heatKernel t (x + d - y) * f y) =
      ∫ y : ℝ, g y by rfl]
  rw [← hshift]
  apply MeasureTheory.integral_congr_ae
  filter_upwards with y
  dsimp [g]
  congr 2
  ring
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter Topology MeasureTheory Real Set
open scoped BoundedContinuousFunction Interval
noncomputable section
namespace Chemotaxis.Paper1
theorem weightedMovingHeatGrowth_le_capMildGrowthBound
    {eta c tau T : ℝ} (heta : 0 ≤ eta) (htau : 0 ≤ tau)
    (htauT : tau ≤ T) :
    weightedMovingHeatGrowth eta c tau ≤ capMildGrowthBound eta c T := by
  unfold weightedMovingHeatGrowth capMildGrowthBound
  apply Real.exp_le_exp.mpr
  have hcoef : eta ^ 2 - c * eta ≤ eta ^ 2 + |c| * eta := by
    have hc : -c * eta ≤ |c| * eta :=
      mul_le_mul_of_nonneg_right (neg_le_abs c) heta
    linarith
  have hA : 0 ≤ eta ^ 2 + |c| * eta := by positivity
  exact (mul_le_mul_of_nonneg_right hcoef htau).trans
    (mul_le_mul_of_nonneg_left htauT hA)
theorem weightedMovingHeatGrowth_neg_le_capMildGrowthBound
    {eta c tau T : ℝ} (heta : 0 ≤ eta) (htau : 0 ≤ tau)
    (htauT : tau ≤ T) :
    weightedMovingHeatGrowth (-eta) c tau ≤
      capMildGrowthBound eta c T := by
  unfold weightedMovingHeatGrowth capMildGrowthBound
  apply Real.exp_le_exp.mpr
  have hcoef : (-eta) ^ 2 - c * (-eta) ≤
      eta ^ 2 + |c| * eta := by
    have hc : c * eta ≤ |c| * eta :=
      mul_le_mul_of_nonneg_right (le_abs_self c) heta
    nlinarith
  have hA : 0 ≤ eta ^ 2 + |c| * eta := by positivity
  exact (mul_le_mul_of_nonneg_right hcoef htau).trans
    (mul_le_mul_of_nonneg_left htauT hA)
/-- Uniform finite-window bound for the value-semigroup Schur mass. -/
theorem capHeatSchurMass_le_capMildGrowthBound
    {eta c tau T : ℝ} (heta : 0 ≤ eta) (htau : 0 ≤ tau)
    (htauT : tau ≤ T) :
    capHeatSchurMass eta c tau ≤ 2 * capMildGrowthBound eta c T := by
  unfold capHeatSchurMass
  linarith [weightedMovingHeatGrowth_le_capMildGrowthBound
      (c := c) heta htau htauT,
    weightedMovingHeatGrowth_neg_le_capMildGrowthBound
      (c := c) heta htau htauT]
/-- Uniform finite-window bound for the gradient-semigroup Schur mass,
split into its regular and inverse-square-root parts. -/
theorem capHeatGradientSchurMass_le_capMildKernel
    {eta c tau T : ℝ} (heta : 0 ≤ eta) (htau : 0 < tau)
    (htauT : tau ≤ T) :
    capHeatGradientSchurMass eta c tau ≤
      2 * capMildGrowthBound eta c T * eta +
        (2 * capMildGrowthBound eta c T *
          (2 / Real.sqrt (4 * Real.pi))) *
            tau ^ (-(1 / 2 : ℝ)) := by
  let G : ℝ := capMildGrowthBound eta c T
  let b : ℝ := 1 / Real.sqrt (Real.pi * tau) + eta
  have hG₂ := weightedMovingHeatGrowth_le_capMildGrowthBound
    (c := c) heta htau.le htauT
  have hG₁ := weightedMovingHeatGrowth_neg_le_capMildGrowthBound
    (c := c) heta htau.le htauT
  have hb : 0 ≤ b := by
    dsimp [b]
    exact add_nonneg (div_nonneg zero_le_one (Real.sqrt_nonneg _)) heta
  have hraw : capHeatGradientSchurMass eta c tau ≤ 2 * G * b := by
    unfold capHeatGradientSchurMass tiltedHeatGradientSchurMass
    dsimp only [G, b] at hG₂ hG₁ ⊢
    calc
      weightedMovingHeatGrowth eta c tau *
            (1 / Real.sqrt (Real.pi * tau) + eta) +
          weightedMovingHeatGrowth (-eta) c tau *
            (1 / Real.sqrt (Real.pi * tau) + eta) ≤
          capMildGrowthBound eta c T *
              (1 / Real.sqrt (Real.pi * tau) + eta) +
            capMildGrowthBound eta c T *
              (1 / Real.sqrt (Real.pi * tau) + eta) :=
        add_le_add (mul_le_mul_of_nonneg_right hG₂ hb)
          (mul_le_mul_of_nonneg_right hG₁ hb)
      _ = 2 * capMildGrowthBound eta c T *
          (1 / Real.sqrt (Real.pi * tau) + eta) := by ring
  have hs : 0 < Real.sqrt (Real.pi * tau) :=
    Real.sqrt_pos.mpr (by positivity)
  have hs4 : Real.sqrt (4 * Real.pi * tau) =
      2 * Real.sqrt (Real.pi * tau) := by
    rw [show 4 * Real.pi * tau = 4 * (Real.pi * tau) by ring,
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
    norm_num
  have hinv : 1 / Real.sqrt (Real.pi * tau) =
      (2 / Real.sqrt (4 * Real.pi)) *
        tau ^ (-(1 / 2 : ℝ)) := by
    calc
      1 / Real.sqrt (Real.pi * tau) =
          2 / Real.sqrt (4 * Real.pi * tau) := by
        rw [hs4]
        field_simp [ne_of_gt hs]
      _ = (2 / Real.sqrt (4 * Real.pi)) *
          tau ^ (-(1 / 2 : ℝ)) :=
        two_div_sqrt_four_pi_mul_eq_rpow_cauchy htau
  calc
    capHeatGradientSchurMass eta c tau ≤ 2 * G * b := hraw
    _ = 2 * capMildGrowthBound eta c T * eta +
        (2 * capMildGrowthBound eta c T *
          (2 / Real.sqrt (4 * Real.pi))) *
            tau ^ (-(1 / 2 : ℝ)) := by
      dsimp only [G, b]
      rw [hinv]
      ring
end Chemotaxis.Paper1
end
end

section
open Filter MeasureTheory Set
noncomputable section
namespace Chemotaxis.Paper1
/-- The moving-frame heat operator commutes with a spatial translation. -/
theorem movingFrameHeatOp_eval_shift_eq_input_shift
    (c t d : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    movingFrameHeatOp c t f (x + d) =
      movingFrameHeatOp c t (fun y => f (y + d)) x := by
  unfold movingFrameHeatOp
  rw [show x + d + c * t = (x + c * t) + d by ring]
  exact wholeLineCauchyHeatOp_eval_shift_eq_input_shift
    t d f (x + c * t)
end Chemotaxis.Paper1
end
end

section
open Filter Topology MeasureTheory Set
open scoped BoundedContinuousFunction Interval
noncomputable section
namespace Chemotaxis.Paper1
theorem spatialDifferenceQuotient_movingFrameHeatOp_buc
    {t : ℝ} (ht : 0 < t) (c h : ℝ) (u : WholeLineBUC) (x : ℝ) :
    spatialDifferenceQuotient h
        (movingFrameHeatOp c t u.1) x =
      movingFrameHeatOp c t
        (wholeLineBUCSpatialDifferenceQuotientCLM h u).1 x := by
  have hlin :
      wholeLineCauchyHeatBUC t ht
          (wholeLineBUCSpatialDifferenceQuotientCLM h u) =
        h⁻¹ • (wholeLineCauchyHeatBUC t ht
            (wholeLineBUCTranslate h u) -
          wholeLineCauchyHeatBUC t ht u) := by
    rw [← wholeLineCauchyHeatBUCCLM_apply,
      ← wholeLineCauchyHeatBUCCLM_apply,
      ← wholeLineCauchyHeatBUCCLM_apply]
    change wholeLineCauchyHeatBUCCLM t ht
        (h⁻¹ • (wholeLineBUCTranslate h u - u)) = _
    rw [map_smul]
    exact congrArg (fun z : WholeLineBUC => h⁻¹ • z)
      (map_sub (wholeLineCauchyHeatBUCCLM t ht)
        (wholeLineBUCTranslate h u) u)
  have hlinval :
      wholeLineCauchyHeatOp t
          (wholeLineBUCSpatialDifferenceQuotientCLM h u).1
          (x + c * t) =
        h⁻¹ * (wholeLineCauchyHeatOp t
            (wholeLineBUCTranslate h u).1 (x + c * t) -
          wholeLineCauchyHeatOp t u.1 (x + c * t)) := by
    simpa only [wholeLineCauchyHeatBUC_apply,
      Submodule.coe_smul, Submodule.coe_sub,
      BoundedContinuousFunction.coe_smul,
      BoundedContinuousFunction.coe_sub,
      Pi.smul_apply, Pi.sub_apply, smul_eq_mul] using
      congrArg (fun w : WholeLineBUC => w.1 (x + c * t)) hlin
  change spatialDifferenceQuotient h
      (movingFrameHeatOp c t u.1) x = _
  rw [spatialDifferenceQuotient,
    movingFrameHeatOp_eval_shift_eq_input_shift]
  change
    (wholeLineCauchyHeatOp t (wholeLineBUCTranslate h u).1
          (x + c * t) -
        wholeLineCauchyHeatOp t u.1 (x + c * t)) / h = _
  rw [div_eq_mul_inv]
  simpa [movingFrameHeatOp, mul_comm] using hlinval.symm
theorem spatialDifferenceQuotient_movingFrameHeatOp
    {t : ℝ} (ht : 0 < t) (c h : ℝ) (u : WholeLineBUC) (x : ℝ) :
    spatialDifferenceQuotient h
        (movingFrameHeatOp c t u.1) x =
      movingFrameHeatOp c t
        (spatialDifferenceQuotient h u.1) x := by
  simpa only [wholeLineBUCSpatialDifferenceQuotientCLM_coe] using
    spatialDifferenceQuotient_movingFrameHeatOp_buc
      ht c h u x
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter MeasureTheory Set
noncomputable section
namespace Chemotaxis.Paper1
/-- A positive-time moving heat output has cap-weighted spatial difference
quotients controlled by its cap-weighted heat-gradient output.  The quotient
is represented by the segment average of the output gradient; it is not moved
onto the input. -/
theorem capWeight_spatialDifferenceQuotient_movingFrameHeatOp_l2_bounded
    {eta R c t h : ℝ} (heta : 0 ≤ eta) (ht : 0 < t) (hh : h ≠ 0)
    {f : ℝ → ℝ} (hf : IsCUnifBdd f)
    (hcap : Integrable (fun y : ℝ =>
      capWeight eta R y * |f y| ^ 2)) :
    Integrable (fun x : ℝ => capWeight eta R x *
        |spatialDifferenceQuotient h
          (movingFrameHeatOp c t f) x| ^ 2) ∧
      (∫ x : ℝ, capWeight eta R x *
          |spatialDifferenceQuotient h
            (movingFrameHeatOp c t f) x| ^ 2) ≤
        Real.exp (2 * eta * |h|) *
          ∫ x : ℝ, capWeight eta R x *
            |movingFrameHeatGradOp c t f x| ^ 2 := by
  rcases hf.2 with ⟨M, hM⟩
  have hfmeas : AEStronglyMeasurable f volume :=
    hf.1.measurable.aestronglyMeasurable
  have hderiv : ∀ x : ℝ,
      HasDerivAt (movingFrameHeatOp c t f)
        (movingFrameHeatGradOp c t f x) x := by
    intro x
    have hbase := wholeLineCauchyHeatOp_hasDerivAt
      (f := f) (t := t) (x := x + c * t) (M := M) ht hfmeas hM
    have hinner : HasDerivAt (fun z : ℝ => z + c * t) 1 x := by
      simpa using (hasDerivAt_id x).add_const (c * t)
    have hsimpa := hbase.comp x hinner; simp only [mul_one, movingFrameHeatGradOp] at hsimpa ⊢;
    exact hsimpa
  have hgradCont : Continuous (movingFrameHeatGradOp c t f) := by
    rw [continuous_iff_continuousAt]
    intro x
    have hbase := wholeLineCauchyHeatGradOp_hasDerivAt
      (f := f) (t := t) (x := x + c * t) (M := M) ht hfmeas hM
    have hinner : HasDerivAt (fun z : ℝ => z + c * t) 1 x := by
      simpa using (hasDerivAt_id x).add_const (c * t)
    have hcomp := hbase.comp x hinner
    exact (by
      exact hcomp.continuousAt)
  have hgradInt := (capWeight_movingFrameHeatGradOp_l2_bounded
    heta ht R c hf.1.measurable hcap).1
  have hseg := capWeight_segmentAverage_sq_integrable_and_integral_le
    (eta := eta) (R := R) (h := h) heta hgradCont hgradInt
  have hquot : ∀ x : ℝ,
      spatialDifferenceQuotient h (movingFrameHeatOp c t f) x =
        ∫ r in (0 : ℝ)..1,
          movingFrameHeatGradOp c t f (x + r * h) := by
    intro x
    have hftc := intervalIntegral.integral_unitInterval_deriv_eq_sub
      (f := movingFrameHeatOp c t f)
      (f' := movingFrameHeatGradOp c t f)
      (z₀ := x) (z₁ := h)
      ((hgradCont.comp
        (continuous_const.add (continuous_id.smul continuous_const))).continuousOn)
      (fun r _ => hderiv (x + r • h))
    unfold spatialDifferenceQuotient
    have hftc' : h * (∫ r in (0 : ℝ)..1,
        movingFrameHeatGradOp c t f (x + r * h)) =
        movingFrameHeatOp c t f (x + h) -
          movingFrameHeatOp c t f x := by
      simpa [smul_eq_mul] using hftc
    rw [← hftc']
    exact mul_div_cancel_left₀ _ hh
  simpa only [hquot] using hseg
/-- Input-energy form of the homogeneous moving-heat difference-quotient
bound. -/
theorem capWeight_spatialDifferenceQuotient_movingFrameHeatOp_l2_bounded_of_input
    {eta R c t h : ℝ} (heta : 0 ≤ eta) (ht : 0 < t) (hh : h ≠ 0)
    {f : ℝ → ℝ} (hf : IsCUnifBdd f)
    (hcap : Integrable (fun y : ℝ =>
      capWeight eta R y * |f y| ^ 2)) :
    Integrable (fun x : ℝ => capWeight eta R x *
        |spatialDifferenceQuotient h
          (movingFrameHeatOp c t f) x| ^ 2) ∧
      (∫ x : ℝ, capWeight eta R x *
          |spatialDifferenceQuotient h
            (movingFrameHeatOp c t f) x| ^ 2) ≤
        Real.exp (2 * eta * |h|) *
          (Real.exp (-t) * capHeatGradientSchurMass eta c t) ^ 2 *
            ∫ y : ℝ, capWeight eta R y * |f y| ^ 2 := by
  have hraw := capWeight_spatialDifferenceQuotient_movingFrameHeatOp_l2_bounded
    (eta := eta) (R := R) (c := c) (t := t) (h := h)
    heta ht hh hf hcap
  have hgrad := capWeight_movingFrameHeatGradOp_l2_bounded
    heta ht R c hf.1.measurable hcap
  refine ⟨hraw.1, hraw.2.trans ?_⟩
  calc
    Real.exp (2 * eta * |h|) *
        ∫ x : ℝ, capWeight eta R x *
          |movingFrameHeatGradOp c t f x| ^ 2 ≤
      Real.exp (2 * eta * |h|) *
        ((Real.exp (-t) * capHeatGradientSchurMass eta c t) ^ 2 *
          ∫ y : ℝ, capWeight eta R y * |f y| ^ 2) :=
      mul_le_mul_of_nonneg_left hgrad.2 (Real.exp_nonneg _)
    _ = Real.exp (2 * eta * |h|) *
          (Real.exp (-t) * capHeatGradientSchurMass eta c t) ^ 2 *
            ∫ y : ℝ, capWeight eta R y * |f y| ^ 2 := by ring
end Chemotaxis.Paper1
end
end

section
open Filter MeasureTheory Set
open scoped RealInnerProductSpace
noncomputable section
namespace Chemotaxis.Paper1
/-- An exact cap-weighted value bound and quotient bound assemble into an
honest `L²` representative of the conjugated raw quotient. -/
theorem exists_capWeighted_rawSpatialDifferenceQuotientL2
    {eta R h B0 B1 : ℝ}
    (heta : 0 ≤ eta) (hB0 : 0 ≤ B0) (hB1 : 0 ≤ B1)
    {w : ℝ → ℝ} (hw : Continuous w)
    (hvalue : Integrable (fun x : ℝ =>
      capWeight eta R x * |w x| ^ 2))
    (hvalue_bound : (∫ x : ℝ,
      capWeight eta R x * |w x| ^ 2) ≤ B0 ^ 2)
    (hquot : Integrable (fun x : ℝ => capWeight eta R x *
      |spatialDifferenceQuotient h w x| ^ 2))
    (hquot_bound : (∫ x : ℝ, capWeight eta R x *
      |spatialDifferenceQuotient h w x| ^ 2) ≤ B1 ^ 2) :
    ∃ Z : WholeLineRealL2,
      ((Z : ℝ → ℝ) =ᵐ[volume] fun x => capWeightSqrt eta R x *
        (eta * w x + spatialDifferenceQuotient h w x)) ∧
      ‖Z‖ ≤ eta * B0 + B1 := by
  let g0 : ℝ → ℝ := fun x => capWeightSqrt eta R x * w x
  let g1 : ℝ → ℝ := fun x => capWeightSqrt eta R x *
    spatialDifferenceQuotient h w x
  have hg0_cont : Continuous g0 := by
    exact (capWeightSqrt_continuous eta R).mul hw
  have hq_cont : Continuous (spatialDifferenceQuotient h w) := by
    unfold spatialDifferenceQuotient
    exact ((hw.comp (continuous_id.add continuous_const)).sub hw).div_const h
  have hg1_cont : Continuous g1 :=
    (capWeightSqrt_continuous eta R).mul hq_cont
  have hg0_sq : Integrable (fun x : ℝ => g0 x ^ 2) := by
    refine hvalue.congr (Eventually.of_forall fun x => ?_)
    exact (capWeightSqrt_mul_sq_eq eta R x (w x)).symm
  have hg1_sq : Integrable (fun x : ℝ => g1 x ^ 2) := by
    refine hquot.congr (Eventually.of_forall fun x => ?_)
    exact (capWeightSqrt_mul_sq_eq eta R x
      (spatialDifferenceQuotient h w x)).symm
  let Z0 : WholeLineRealL2 := wholeLineRealL2OfSqIntegrable
    g0 hg0_cont.aestronglyMeasurable hg0_sq
  let Z1 : WholeLineRealL2 := wholeLineRealL2OfSqIntegrable
    g1 hg1_cont.aestronglyMeasurable hg1_sq
  have hZ0_rep : ((Z0 : ℝ → ℝ) =ᵐ[volume] g0) :=
    wholeLineRealL2OfSqIntegrable_coe_ae
      g0 hg0_cont.aestronglyMeasurable hg0_sq
  have hZ1_rep : ((Z1 : ℝ → ℝ) =ᵐ[volume] g1) :=
    wholeLineRealL2OfSqIntegrable_coe_ae
      g1 hg1_cont.aestronglyMeasurable hg1_sq
  have hZ0_norm_sq : ‖Z0‖ ^ 2 = ∫ x : ℝ, g0 x ^ 2 :=
    wholeLineRealL2OfSqIntegrable_norm_sq
      g0 hg0_cont.aestronglyMeasurable hg0_sq
  have hZ1_norm_sq : ‖Z1‖ ^ 2 = ∫ x : ℝ, g1 x ^ 2 :=
    wholeLineRealL2OfSqIntegrable_norm_sq
      g1 hg1_cont.aestronglyMeasurable hg1_sq
  have hZ0_norm : ‖Z0‖ ≤ B0 := by
    apply (sq_le_sq₀ (norm_nonneg Z0) hB0).mp
    rw [hZ0_norm_sq]
    calc
      (∫ x : ℝ, g0 x ^ 2) =
          ∫ x : ℝ, capWeight eta R x * |w x| ^ 2 := by
        apply integral_congr_ae
        exact Eventually.of_forall fun x =>
          capWeightSqrt_mul_sq_eq eta R x (w x)
      _ ≤ B0 ^ 2 := hvalue_bound
  have hZ1_norm : ‖Z1‖ ≤ B1 := by
    apply (sq_le_sq₀ (norm_nonneg Z1) hB1).mp
    rw [hZ1_norm_sq]
    calc
      (∫ x : ℝ, g1 x ^ 2) =
          ∫ x : ℝ, capWeight eta R x *
            |spatialDifferenceQuotient h w x| ^ 2 := by
        apply integral_congr_ae
        exact Eventually.of_forall fun x =>
          capWeightSqrt_mul_sq_eq eta R x
            (spatialDifferenceQuotient h w x)
      _ ≤ B1 ^ 2 := hquot_bound
  let Z : WholeLineRealL2 := eta • Z0 + Z1
  refine ⟨Z, ?_, ?_⟩
  · have hsmul : (((eta • Z0 : WholeLineRealL2) : ℝ → ℝ) =ᵐ[volume]
        fun x => eta * Z0 x) := by
      exact Lp.coeFn_smul eta Z0
    have hadd : ((Z : ℝ → ℝ) =ᵐ[volume]
        fun x => (eta • Z0) x + Z1 x) := by
      exact Lp.coeFn_add (eta • Z0) Z1
    filter_upwards [hsmul, hadd, hZ0_rep, hZ1_rep]
      with x hsmulx haddx h0 h1
    rw [haddx, hsmulx, h0, h1]
    dsimp only [g0, g1]
    ring
  · calc
      ‖Z‖ ≤ ‖eta • Z0‖ + ‖Z1‖ := by
        simpa only [Z] using norm_add_le (eta • Z0) Z1
      _ = eta * ‖Z0‖ + ‖Z1‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg heta]
      _ ≤ eta * B0 + B1 :=
        add_le_add (mul_le_mul_of_nonneg_left hZ0_norm heta) hZ1_norm
end Chemotaxis.Paper1
end
end

section
open Filter Topology MeasureTheory Real Set Function
open scoped BoundedContinuousFunction Interval NNReal
noncomputable section
namespace Chemotaxis.Paper1
/-- The conjugated raw quotient commutes with the moving value heat flow. -/
theorem rawSpatialDifferenceQuotient_movingFrameHeatOp_buc
    {t : ℝ} (ht : 0 < t) (c h eta : ℝ)
    (u : WholeLineBUC) (x : ℝ) :
    eta * movingFrameHeatOp c t u.1 x +
        spatialDifferenceQuotient h
          (movingFrameHeatOp c t u.1) x =
      movingFrameHeatOp c t
        (fun y => eta * u.1 y + spatialDifferenceQuotient h u.1 y) x := by
  rw [spatialDifferenceQuotient_movingFrameHeatOp ht c h u x]
  let q : WholeLineBUC := wholeLineBUCSpatialDifferenceQuotientCLM h u
  have hlin : wholeLineCauchyHeatBUC t ht (eta • u + q) =
      eta • wholeLineCauchyHeatBUC t ht u +
        wholeLineCauchyHeatBUC t ht q := by
    rw [← wholeLineCauchyHeatBUCCLM_apply,
      ← wholeLineCauchyHeatBUCCLM_apply,
      ← wholeLineCauchyHeatBUCCLM_apply]
    exact (wholeLineCauchyHeatBUCCLM t ht).map_add (eta • u) q |>.trans
      (congrArg (fun z => z + wholeLineCauchyHeatBUCCLM t ht q)
        ((wholeLineCauchyHeatBUCCLM t ht).map_smul eta u))
  have hpoint := congrArg
    (fun w : WholeLineBUC => w.1 (x + c * t)) hlin
  have hq : q.1 = spatialDifferenceQuotient h u.1 := by
    exact wholeLineBUCSpatialDifferenceQuotientCLM_coe h u
  change eta * wholeLineCauchyHeatOp t u.1 (x + c * t) +
      wholeLineCauchyHeatOp t (spatialDifferenceQuotient h u.1)
        (x + c * t) = _
  have hsimpa := hpoint.symm; simp only [movingFrameHeatOp, wholeLineCauchyHeatBUC_apply,
    Submodule.coe_add, Submodule.coe_smul,
    BoundedContinuousFunction.coe_add, BoundedContinuousFunction.coe_smul,
    Pi.add_apply, smul_eq_mul, q, hq] at hsimpa ⊢; exact hsimpa
end Chemotaxis.Paper1
end
end

section
open Filter Topology MeasureTheory Real Set Function
open scoped BoundedContinuousFunction Interval NNReal
noncomputable section
namespace Chemotaxis.Paper1
/-- Value moving heat flow commutes with the raw quotient, in the named raw
interface. -/
theorem rawSpatialDifferenceQuotient_movingFrameHeatOp
    {t : ℝ} (ht : 0 < t) (c h eta : ℝ)
    (u : WholeLineBUC) (x : ℝ) :
    rawSpatialDifferenceQuotient eta h
        (movingFrameHeatOp c t u.1) x =
      movingFrameHeatOp c t
        (rawSpatialDifferenceQuotient eta h u.1) x := by
  exact rawSpatialDifferenceQuotient_movingFrameHeatOp_buc
    ht c h eta u x
end Chemotaxis.Paper1
end
end

section
open MeasureTheory Real Set
noncomputable section
namespace Chemotaxis.Paper1
 theorem sqrt_exp_two_mul (a : ℝ) :
    Real.sqrt (Real.exp (2 * a)) = Real.exp a := by
  rw [show Real.exp (2 * a) = Real.exp a ^ 2 by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring]
  rw [Real.sqrt_sq_eq_abs, abs_of_pos (Real.exp_pos a)]
end Chemotaxis.Paper1
end
end

open MeasureTheory Real Set
open Chemotaxis
open Chemotaxis.Paper1

theorem solution
    {eta R c t h T F : ℝ}
    (heta : 0 ≤ eta) (ht : 0 < t) (htT : t ≤ T)
    (hh : h ≠ 0) (habs : |h| ≤ 1) (hF : 0 ≤ F)
    (f : WholeLineBUC)
    (hcap : Integrable (fun y : ℝ =>
      capWeight eta R y * |f.1 y| ^ 2))
    (henergy : (∫ y : ℝ,
      capWeight eta R y * |f.1 y| ^ 2) ≤ F ^ 2) :
    ∃ Z : WholeLineRealL2,
      ((Z : ℝ → ℝ) =ᵐ[volume] fun x => capWeightSqrt eta R x *
        movingFrameHeatOp c t
          (rawSpatialDifferenceQuotient eta h f.1) x) ∧
      ‖Z‖ ≤
        ((2 * capMildGrowthBound eta c T * eta) +
          Real.exp eta *
            (2 * capMildGrowthBound eta c T * eta +
              (2 * capMildGrowthBound eta c T *
                (2 / Real.sqrt (4 * Real.pi))) *
                  t ^ (-(1 / 2 : ℝ)))) * F := by
  let B0 : ℝ := Real.exp (-t) * capHeatSchurMass eta c t * F
  let B1 : ℝ := Real.sqrt (Real.exp (2 * eta * |h|)) *
    (Real.exp (-t) * capHeatGradientSchurMass eta c t) * F
  have hB0 : 0 ≤ B0 := by
    dsimp only [B0]
    exact mul_nonneg
      (mul_nonneg (Real.exp_nonneg _)
        (capHeatSchurMass_pos eta c t).le) hF
  have hB1 : 0 ≤ B1 := by
    dsimp only [B1]
    exact mul_nonneg
      (mul_nonneg (Real.sqrt_nonneg _)
        (mul_nonneg (Real.exp_nonneg _)
          (capHeatGradientSchurMass_pos ht heta c).le)) hF
  have hvalue := capWeight_movingFrameHeatOp_l2_bounded
    heta ht R c f.1.continuous.measurable hcap
  have hvalue_bound :
      (∫ x : ℝ, capWeight eta R x *
        |movingFrameHeatOp c t f.1 x| ^ 2) ≤ B0 ^ 2 := by
    calc
      (∫ x : ℝ, capWeight eta R x *
          |movingFrameHeatOp c t f.1 x| ^ 2) ≤
          (Real.exp (-t) * capHeatSchurMass eta c t) ^ 2 *
            ∫ y : ℝ, capWeight eta R y * |f.1 y| ^ 2 := hvalue.2
      _ ≤ (Real.exp (-t) * capHeatSchurMass eta c t) ^ 2 * F ^ 2 :=
        mul_le_mul_of_nonneg_left henergy (sq_nonneg _)
      _ = B0 ^ 2 := by dsimp only [B0]; ring
  have hquot :=
    capWeight_spatialDifferenceQuotient_movingFrameHeatOp_l2_bounded_of_input
      (eta := eta) (R := R) (c := c) (t := t) (h := h)
        heta ht hh (WholeLineBUC.isCUnifBdd f) hcap
  have hquot_bound :
      (∫ x : ℝ, capWeight eta R x *
        |spatialDifferenceQuotient h
          (movingFrameHeatOp c t f.1) x| ^ 2) ≤ B1 ^ 2 := by
    calc
      (∫ x : ℝ, capWeight eta R x *
          |spatialDifferenceQuotient h
            (movingFrameHeatOp c t f.1) x| ^ 2) ≤
          Real.exp (2 * eta * |h|) *
            (Real.exp (-t) * capHeatGradientSchurMass eta c t) ^ 2 *
              ∫ y : ℝ, capWeight eta R y * |f.1 y| ^ 2 := hquot.2
      _ ≤ Real.exp (2 * eta * |h|) *
            (Real.exp (-t) * capHeatGradientSchurMass eta c t) ^ 2 * F ^ 2 := by
        exact mul_le_mul_of_nonneg_left henergy
          (mul_nonneg (Real.exp_nonneg _) (sq_nonneg _))
      _ = B1 ^ 2 := by
        dsimp only [B1]
        calc
          Real.exp (2 * eta * |h|) *
                (Real.exp (-t) * capHeatGradientSchurMass eta c t) ^ 2 * F ^ 2 =
              Real.sqrt (Real.exp (2 * eta * |h|)) ^ 2 *
                (Real.exp (-t) * capHeatGradientSchurMass eta c t) ^ 2 * F ^ 2 := by
            rw [Real.sq_sqrt (Real.exp_pos _).le]
          _ = (Real.sqrt (Real.exp (2 * eta * |h|)) *
                (Real.exp (-t) * capHeatGradientSchurMass eta c t) * F) ^ 2 := by
            ring
  rcases (WholeLineBUC.isCUnifBdd f).2 with ⟨M, hM⟩
  have hheatCont : Continuous (movingFrameHeatOp c t f.1) := by
    rw [continuous_iff_continuousAt]
    intro x
    have hbase := wholeLineCauchyHeatOp_hasDerivAt
      (f := f.1) (t := t) (x := x + c * t) (M := M) ht
        f.1.continuous.aestronglyMeasurable hM
    have hinner : HasDerivAt (fun z : ℝ => z + c * t) 1 x := by
      simpa using (hasDerivAt_id x).add_const (c * t)
    exact (hbase.comp x hinner).continuousAt
  rcases exists_capWeighted_rawSpatialDifferenceQuotientL2
      (w := movingFrameHeatOp c t f.1)
      heta hB0 hB1 hheatCont
      hvalue.1 hvalue_bound hquot.1 hquot_bound with
    ⟨Z, hZrep, hZnorm⟩
  have hcomm : ∀ x,
      rawSpatialDifferenceQuotient eta h
          (movingFrameHeatOp c t f.1) x =
        movingFrameHeatOp c t
          (rawSpatialDifferenceQuotient eta h f.1) x :=
    rawSpatialDifferenceQuotient_movingFrameHeatOp ht c h eta f
  refine ⟨Z, hZrep.trans (Filter.Eventually.of_forall fun x => by
    change capWeightSqrt eta R x *
        rawSpatialDifferenceQuotient eta h
          (movingFrameHeatOp c t f.1) x =
      capWeightSqrt eta R x * movingFrameHeatOp c t
        (rawSpatialDifferenceQuotient eta h f.1) x
    rw [hcomm x]), ?_⟩
  have hheat : Real.exp (-t) * capHeatSchurMass eta c t ≤
      2 * capMildGrowthBound eta c T := by
    have hexp : Real.exp (-t) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht.le)
    calc
      Real.exp (-t) * capHeatSchurMass eta c t ≤
          1 * capHeatSchurMass eta c t :=
        mul_le_mul_of_nonneg_right hexp
          (capHeatSchurMass_pos eta c t).le
      _ = capHeatSchurMass eta c t := one_mul _
      _ ≤ 2 * capMildGrowthBound eta c T :=
        capHeatSchurMass_le_capMildGrowthBound
          (c := c) heta ht.le htT
  have hgrad : Real.exp (-t) * capHeatGradientSchurMass eta c t ≤
      2 * capMildGrowthBound eta c T * eta +
        (2 * capMildGrowthBound eta c T *
          (2 / Real.sqrt (4 * Real.pi))) *
            t ^ (-(1 / 2 : ℝ)) := by
    have hexp : Real.exp (-t) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht.le)
    calc
      Real.exp (-t) * capHeatGradientSchurMass eta c t ≤
          1 * capHeatGradientSchurMass eta c t :=
        mul_le_mul_of_nonneg_right hexp
          (capHeatGradientSchurMass_pos ht heta c).le
      _ = capHeatGradientSchurMass eta c t := one_mul _
      _ ≤ 2 * capMildGrowthBound eta c T * eta +
          (2 * capMildGrowthBound eta c T *
            (2 / Real.sqrt (4 * Real.pi))) *
              t ^ (-(1 / 2 : ℝ)) :=
        capHeatGradientSchurMass_le_capMildKernel
          (c := c) heta ht htT
  have hsqrt : Real.sqrt (Real.exp (2 * eta * |h|)) ≤ Real.exp eta := by
    have hsqrtEq : Real.sqrt (Real.exp (2 * eta * |h|)) =
        Real.exp (eta * |h|) := by
      convert sqrt_exp_two_mul (eta * |h|) using 1; ring_nf
    rw [hsqrtEq]
    exact Real.exp_le_exp.mpr
      (mul_le_of_le_one_right heta habs)
  let K : ℝ := 2 * capMildGrowthBound eta c T * eta +
    (2 * capMildGrowthBound eta c T *
      (2 / Real.sqrt (4 * Real.pi))) * t ^ (-(1 / 2 : ℝ))
  have hK : 0 ≤ K := by
    dsimp only [K]
    have hG : 0 ≤ capMildGrowthBound eta c T :=
      (Real.exp_pos _).le
    have hfrac : 0 ≤ 2 / Real.sqrt (4 * Real.pi) :=
      div_nonneg (by norm_num) (Real.sqrt_nonneg _)
    exact add_nonneg
      (mul_nonneg (mul_nonneg (by norm_num) hG) heta)
      (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hG) hfrac)
        (Real.rpow_nonneg ht.le _))
  have hB0le : B0 ≤ 2 * capMildGrowthBound eta c T * F := by
    exact mul_le_mul_of_nonneg_right hheat hF
  have hB1le : B1 ≤ Real.exp eta * K * F := by
    dsimp only [B1]
    have hprod : Real.sqrt (Real.exp (2 * eta * |h|)) *
          (Real.exp (-t) * capHeatGradientSchurMass eta c t) ≤
        Real.exp eta * K := by
      exact mul_le_mul hsqrt hgrad
        (mul_nonneg (Real.exp_nonneg _)
          (capHeatGradientSchurMass_pos ht heta c).le)
        (Real.exp_nonneg _)
    exact mul_le_mul_of_nonneg_right hprod hF
  calc
    ‖Z‖ ≤ eta * B0 + B1 := hZnorm
    _ ≤ eta * (2 * capMildGrowthBound eta c T * F) +
        Real.exp eta * K * F := by
      exact add_le_add (mul_le_mul_of_nonneg_left hB0le heta) hB1le
    _ = ((2 * capMildGrowthBound eta c T * eta) +
          Real.exp eta *
            (2 * capMildGrowthBound eta c T * eta +
              (2 * capMildGrowthBound eta c T *
                (2 / Real.sqrt (4 * Real.pi))) *
                  t ^ (-(1 / 2 : ℝ)))) * F := by ring
