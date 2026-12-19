-- Prove2me | solution 1 for CVQKD.Resolution.integral_weightedDensity
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:16:48.054513+00:00
-- url     : https://prove2.me/submissions/8a819d36-79cb-4103-84b3-60e87fbc1ed1

import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_72.hex_9d.Def_CVQKD_Gaussian_RadialTail
import Definitions.hex_df.hex_ac.Def_CVQKD_Resolution_BallAlgebra
import Definitions.hex_85.hex_25.Def_CVQKD_Resolution_MatrixBallMass
import Definitions.hex_c7.hex_e3.Def_CVQKD_Resolution_MatrixJacobian
import Definitions.hex_c0.hex_3f.Def_CVQKD_Resolution_Measure
import Definitions.hex_32.hex_ae.Def_CVQKD_Resolution_Sectors
import Definitions.hex_0f.hex_c5.Def_CVQKD_Resolution_UnitBall
import Definitions.hex_19.hex_a5.Def_CVQKD_Resolution_WeightedMeasure
import Theorems.hex_ac.hex_46.Thm_CVQKD_Resolution_columnMatrix_volume_preserving
import Theorems.hex_0d.hex_b9.Thm_CVQKD_Resolution_integral_unitBall_weight
import Theorems.hex_b1.hex_92.Thm_CVQKD_Resolution_map_toEuclideanLin_volume
import Theorems.hex_06.hex_19.Thm_CVQKD_Resolution_matrixBall_subset_closedBall

noncomputable section

section
/-! Exact determinant-weight mass on the literal complex 2×2 matrix ball.
The column substitution `(z,v) ↦ [z, sqrt(I-zz†)v]` has real fiber Jacobian
`1-‖z‖²` and determinant defect `(1-‖z‖²)(1-‖v‖²)`. Both claims and the domain
bijection are proved below. Ordinary coordinate-volume preservation, actual
integrability and Fubini reduce the integral to the checked C² unit-ball masses.
No reproducing-kernel or resolution identity is assumed. -/

set_option backward.isDefEq.respectTransparency false

open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.Elementwise CVQKD.Resolution
open MeasureTheory Matrix Set
namespace CVQKD.Resolution
open CVQKD.Fock

private theorem columnMatrix_zero_mem_iff (z : TwoComplex) :
    columnMatrix z 0 ∈ matrixBall ↔ ‖z‖ < 1 := by
  rw [matrixBall_eq_trace_det]
  change (0 < (leftDefect (columnMatrix z 0)).trace.re ∧
    0 < normalizingDeterminant (columnMatrix z 0)) ↔ _
  rw [column_defect_trace, normalizingDeterminant_eq_re_det]
  change (0 < 2 - ‖z‖ ^ 2 ∧ 0 < (leftDefect (columnMatrix z 0)).det.re) ↔ _
  rw [column_defect_det, Complex.ofReal_re]
  constructor
  · intro h; nlinarith [norm_nonneg z]
  · intro h; constructor <;> nlinarith [norm_nonneg z]

private theorem columnRoot_mul_self (z : TwoComplex) (hz : ‖z‖ < 1) :
    columnRoot z * columnRoot z = leftDefect (columnMatrix z 0) :=
  leftRoot_mul_self _ ((columnMatrix_zero_mem_iff z).mpr hz)

private theorem columnRoot_isUnit (z : TwoComplex) (hz : ‖z‖ < 1) : IsUnit (columnRoot z) :=
  leftRoot_isUnit _ ((columnMatrix_zero_mem_iff z).mpr hz)

private theorem leftDefect_columnTransform (z v : TwoComplex) (hz : ‖z‖ < 1) :
    leftDefect (columnMatrix z (columnTransform z v)) =
      columnRoot z * leftDefect (columnMatrix v 0) * columnRoot z := by
  have hroot := columnRoot_mul_self z hz
  simp only [leftDefect, columnMatrix_mul_conjTranspose] at hroot ⊢
  have hz0 : vecMulVec (fun _ : Fin 2 => (0 : ℂ)) (star (fun _ : Fin 2 => (0 : ℂ))) = 0 := by
    ext i j
    simp [Matrix.vecMulVec]
  simp only [PiLp.zero_apply, hz0, add_zero] at hroot ⊢
  rw [columnTransform_outer, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hroot]
  noncomm_ring

private theorem columnTransform_mem_iff (z v : TwoComplex) (hz : ‖z‖ < 1) :
    columnMatrix z (columnTransform z v) ∈ matrixBall ↔ ‖v‖ < 1 := by
  change (leftDefect (columnMatrix z (columnTransform z v))).PosDef ↔ _
  rw [leftDefect_columnTransform z v hz]
  have h := (columnRoot_isUnit z hz).posDef_star_left_conjugate_iff
    (x := leftDefect (columnMatrix v 0))
  rw [Matrix.star_eq_conjTranspose, (columnRoot_hermitian z).eq] at h
  rw [h]
  exact columnMatrix_zero_mem_iff v

private theorem normalizingDeterminant_columnTransform (z v : TwoComplex) (hz : ‖z‖ < 1) :
    normalizingDeterminant (columnMatrix z (columnTransform z v)) =
      (1 - ‖z‖ ^ 2) * (1 - ‖v‖ ^ 2) := by
  rw [normalizingDeterminant_eq_re_det]
  change (leftDefect (columnMatrix z (columnTransform z v))).det.re = _
  rw [leftDefect_columnTransform z v hz, Matrix.det_mul, Matrix.det_mul]
  have hdet : (columnRoot z).det * (columnRoot z).det = (1 - ‖z‖ ^ 2 : ℝ) := by
    rw [← Matrix.det_mul, columnRoot_mul_self z hz, column_defect_det]
  rw [mul_right_comm, hdet, column_defect_det, ← Complex.ofReal_mul, Complex.ofReal_re]

private theorem normSq_det_columnRoot (z : TwoComplex) (hz : ‖z‖ < 1) :
    Complex.normSq (columnRoot z).det = 1 - ‖z‖ ^ 2 := by
  apply Complex.ofReal_injective
  rw [← Complex.mul_conj]
  have hc : starRingEnd ℂ (columnRoot z).det = (columnRoot z).det := by
    change star ((columnRoot z).det) = _
    rw [← Matrix.det_conjTranspose, (columnRoot_hermitian z).eq]
  rw [hc, ← Matrix.det_mul, columnRoot_mul_self z hz, column_defect_det]

private theorem first_column_norm_lt_one {z w : TwoComplex}
    (hA : columnMatrix z w ∈ matrixBall) : ‖z‖ < 1 := by
  have h := ((conjTranspose_mem_matrixBall_iff _).mpr hA).diag_pos (i := (0 : Fin 2))
  have hr := (Complex.pos_iff.mp h).1
  have hs : 0 < 1 - ‖z‖ ^ 2 := by
    simpa [Matrix.sub_apply, Matrix.one_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, columnMatrix, Fin.sum_univ_two,
      EuclideanSpace.norm_sq_eq, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq,
      -Complex.ofReal_pow] using hr
  nlinarith [norm_nonneg z]

private theorem integral_comp_columnTransform (z : TwoComplex) (hz : ‖z‖ < 1)
    (f : TwoComplex → ℝ) (hf : StronglyMeasurable f) :
    (∫ w, f w) = (1 - ‖z‖ ^ 2) * ∫ v, f (columnTransform z v) := by
  have hdet : (columnRoot z).det ≠ 0 :=
    isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp (columnRoot_isUnit z hz))
  have hmap := map_toEuclideanLin_volume (columnRoot z) hdet
  have hi := integral_map_of_stronglyMeasurable (μ := (volume : Measure TwoComplex))
    (columnRoot z).toEuclideanLin.toContinuousLinearMap.continuous.measurable hf
  change (∫ y, f y ∂Measure.map ((columnRoot z).toEuclideanLin : TwoComplex → TwoComplex) volume) = _ at hi
  rw [hmap, integral_smul_measure, normSq_det_columnRoot z hz,
    ENNReal.toReal_ofReal (inv_nonneg.mpr (by nlinarith [norm_nonneg z]))] at hi
  change (1 - ‖z‖ ^ 2)⁻¹ * (∫ w, f w) = ∫ v, f (columnTransform z v) at hi
  have hd : 1 - ‖z‖ ^ 2 ≠ 0 := by nlinarith [norm_nonneg z]
  rw [← hi]
  field_simp

private theorem integrable_matrixBallWeight (m : ℕ) : Integrable (matrixBallWeight m) := by
  have hi : IntegrableOn (fun A : ParameterMatrix => normalizingDeterminant A ^ m)
      matrixBall volume :=
    ((continuous_normalizingDeterminant.pow m).continuousOn.integrableOn_compact
      (isCompact_closedBall (0 : ParameterMatrix) 1)).mono_set matrixBall_subset_closedBall
  exact (integrable_indicator_iff measurableSet_matrixBall).mpr hi

private theorem matrixBallWeight_columnTransform (m : ℕ) (z v : TwoComplex) (hz : ‖z‖ < 1) :
    matrixBallWeight m (columnMatrix z (columnTransform z v)) =
      (1 - ‖z‖ ^ 2) ^ m * (Metric.ball (0 : TwoComplex) 1).indicator
        (fun v => (1 - ‖v‖ ^ 2) ^ m) v := by
  by_cases hv : ‖v‖ < 1
  · rw [matrixBallWeight, Set.indicator_of_mem ((columnTransform_mem_iff z v hz).mpr hv),
      Set.indicator_of_mem (by simpa only [Metric.mem_ball, dist_zero_right] using hv),
      normalizingDeterminant_columnTransform z v hz, mul_pow]
  · rw [matrixBallWeight, Set.indicator_of_notMem
      (fun h => hv ((columnTransform_mem_iff z v hz).mp h)),
      Set.indicator_of_notMem (by simpa only [Metric.mem_ball, dist_zero_right] using hv), mul_zero]

private theorem integral_matrixBallWeight_column (m : ℕ) (z : TwoComplex) :
    (∫ w, matrixBallWeight m (columnMatrix z w)) =
      (Metric.ball (0 : TwoComplex) 1).indicator
        (fun z => (1 - ‖z‖ ^ 2) ^ (m + 1) *
          (Real.pi ^ 2 / (((m : ℝ) + 1) * (m + 2)))) z := by
  by_cases hz : ‖z‖ < 1
  · rw [Set.indicator_of_mem (by simpa only [Metric.mem_ball, dist_zero_right] using hz)]
    have hf : StronglyMeasurable (fun w => matrixBallWeight m (columnMatrix z w)) :=
      (stronglyMeasurable_matrixBallWeight m).comp_measurable
        (continuous_columnMatrix.comp (continuous_const.prodMk continuous_id)).measurable
    rw [integral_comp_columnTransform z hz _ hf]
    simp_rw [matrixBallWeight_columnTransform m z _ hz]
    rw [integral_const_mul, integral_indicator measurableSet_ball, integral_unitBall_weight,
      pow_succ]
    ring
  · rw [Set.indicator_of_notMem (by simpa only [Metric.mem_ball, dist_zero_right] using hz)]
    apply integral_eq_zero_of_ae
    exact Filter.Eventually.of_forall (fun w => Set.indicator_of_notMem
      (fun h => hz (first_column_norm_lt_one h)) _)

private theorem integral_matrixBall_det_weight (m : ℕ) :
    (∫ A in matrixBall, normalizingDeterminant A ^ m) =
      Real.pi ^ 4 / (((m : ℝ) + 1) * (m + 2) ^ 2 * (m + 3)) := by
  have hi := columnMatrix_volume_preserving.integrable_comp_of_integrable
    (integrable_matrixBallWeight m)
  rw [Measure.volume_eq_prod] at hi
  dsimp only [Function.comp_def] at hi
  have hc := integral_map_of_stronglyMeasurable columnMatrix_volume_preserving.measurable
    (stronglyMeasurable_matrixBallWeight m) (μ := volume)
  rw [columnMatrix_volume_preserving.map_eq] at hc
  rw [← integral_indicator measurableSet_matrixBall]
  change (∫ A, matrixBallWeight m A) = _
  rw [hc, Measure.volume_eq_prod, integral_prod _ hi]
  simp_rw [integral_matrixBallWeight_column]
  rw [integral_indicator measurableSet_ball, integral_mul_const, integral_unitBall_weight]
  push_cast
  have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
  have hm2 : (m : ℝ) + 2 ≠ 0 := by positivity
  have hm3 : (m : ℝ) + 3 ≠ 0 := by positivity
  field_simp [hm1, hm2, hm3]
  ring
end CVQKD.Resolution
end

/-! Exact determinant-weight mass on the literal complex 2×2 matrix ball.
The column substitution `(z,v) ↦ [z, sqrt(I-zz†)v]` has real fiber Jacobian
`1-‖z‖²` and determinant defect `(1-‖z‖²)(1-‖v‖²)`. Both claims and the domain
bijection are proved below. Ordinary coordinate-volume preservation, actual
integrability and Fubini reduce the integral to the checked C² unit-ball masses.
No reproducing-kernel or resolution identity is assumed. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.Elementwise CVQKD.Resolution
open MeasureTheory Matrix Set
open CVQKD
open CVQKD.Resolution
open CVQKD.Fock

theorem solution {n : ℕ} (hn : 4 ≤ n) :
    (∫ A in matrixBall, weightedDensity n A) = 1 := by
  change (∫ A in matrixBall,
    Gaussian.aN n / Real.pi ^ 4 * normalizingDeterminant A ^ (n - 4)) = _
  rw [integral_const_mul, integral_matrixBall_det_weight]
  rw [Nat.cast_sub hn]
  norm_num only [Nat.cast_ofNat]
  unfold Gaussian.aN
  have hn' : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hp : Real.pi ≠ 0 := Real.pi_ne_zero
  have hn1 : (n : ℝ) - 1 ≠ 0 := by linarith
  have hn2 : (n : ℝ) - 2 ≠ 0 := by linarith
  have hn3 : (n : ℝ) - 3 ≠ 0 := by linarith
  have h1 : (n : ℝ) - 4 + 1 = n - 3 := by ring
  have h2 : (n : ℝ) - 4 + 2 = n - 2 := by ring
  have h3 : (n : ℝ) - 4 + 3 = n - 1 := by ring
  rw [h1, h2, h3]
  field_simp
