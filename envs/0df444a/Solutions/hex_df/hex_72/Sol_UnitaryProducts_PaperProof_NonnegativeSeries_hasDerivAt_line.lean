-- Prove2me | solution 1 for UnitaryProducts.PaperProof.NonnegativeSeries.hasDerivAt_line
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T22:56:29.197099+00:00
-- url     : https://prove2.me/submissions/5b2778b0-5f67-4e97-b86c-f6546fe3357f

module
public import Definitions.hex_2b.hex_0d.Def_UnitaryProducts_PaperProof_UnifiedDerivative
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Definitions.hex_bf.hex_0a.Def_UnitaryProducts_PaperProof_GeneralSeries
public import Theorems.hex_6e.hex_b6.Thm_UnitaryProducts_PaperProof_NonnegativeSeries_summable_derivative
public import Theorems.hex_c3.hex_ff.Thm_UnitaryProducts_PaperProof_NonnegativeSeries_summable_norm
public import Theorems.hex_45.hex_9e.Thm_UnitaryProducts_Corrector_norm_cubicPowDerivative_le
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Complex Real Set Filter
open scoped Topology BigOperators Matrix.Norms.L2Operator
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper
open UnitaryProducts.Paper.UnitStepsProse
open UnitaryProducts UnitaryProducts.PaperProof
attribute [local instance] matrixCStarAlgebra
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] [NormOneClass A]
namespace UnitaryProducts.PaperProof
namespace NonnegativeSeries
theorem _root_.solution {c : ℕ → ℝ} (hc : NonnegativeSeries c)
    {a b : A} (ha : ‖a‖ < 2 * π) :
    HasDerivAt (fun z : ℂ ↦ algebraSeries c (a + z • b))
      (∑' n, (c n : ℂ) • cubicPowDerivative a b n) 0 := by
  let r : ℝ := (‖a‖ + 2 * π) / 2
  have hra : ‖a‖ < r := by dsimp [r]; linarith
  have hr : r < 2 * π := by dsimp [r]; linarith
  have hr0 : 0 ≤ r := (norm_nonneg a).trans hra.le
  let δ : ℝ := (r - ‖a‖) / (‖b‖ + 1)
  have hb1 : 0 < ‖b‖ + 1 := by positivity
  have hδ : 0 < δ := div_pos (sub_pos.mpr hra) hb1
  have hab (z : ℂ) (hz : z ∈ Metric.ball 0 δ) : ‖a + z • b‖ ≤ r := by
    have hzn : ‖z‖ < (r - ‖a‖) / (‖b‖ + 1) := mem_ball_zero_iff.mp hz
    have hle : ‖z‖ * ‖b‖ ≤ ‖z‖ * (‖b‖ + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg z)
    linarith [norm_add_le a (z • b), norm_smul z b, (lt_div_iff₀ hb1).mp hzn]
  have hline (z : ℂ) : HasDerivAt (fun y : ℂ ↦ a + y • b) b z := by
    simpa using ((hasDerivAt_id z).smul_const b).const_add a
  have hd := hasDerivAt_tsum_of_isPreconnected
    (u := fun n ↦ (c n * n * r ^ (n - 1)) * ‖b‖)
    (g := fun n z ↦ (c n : ℂ) • (a + z • b) ^ n)
    (g' := fun n z ↦ (c n : ℂ) • cubicPowDerivative (a + z • b) b n)
    ((hc.summable_derivative hr0 hr).mul_right ‖b‖)
    Metric.isOpen_ball (convex_ball (0 : ℂ) δ).isPreconnected
    (fun n z _ ↦ ?_) (fun n z hz ↦ ?_)
    (y₀ := (0 : ℂ)) (Metric.mem_ball_self hδ) ?_ (Metric.mem_ball_self hδ)
  · simpa only [zero_smul, add_zero, algebraSeries] using hd
  · refine ((((hline z).fun_pow' n).const_smul (c n : ℂ)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
    simp only [cubicPowDerivative, Nat.pred_eq_sub_one]
  · rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hc.nonneg n)]
    exact (mul_le_mul_of_nonneg_left (norm_cubicPowDerivative_le (hab z hz) n)
      (hc.nonneg n)).trans_eq (by ring)
  · simpa only [zero_smul, add_zero] using (hc.summable_norm le_rfl ha).of_norm
end NonnegativeSeries
end UnitaryProducts.PaperProof
