-- Prove2me | solution 1 for OAI.VelocityDetection.MachineCylinder.analytic_result
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-01T09:45:49.401621+00:00
-- url     : https://prove2.me/submissions/bd3d4feb-072d-4e0e-a6c8-809c8603a90a

import Mathlib
import Definitions.hex_94.hex_e7.Def_NavierStokesVelocity
import Definitions.hex_a6.hex_bc.Def_VelocityDetectionPrograms
import Definitions.hex_c7.hex_42.Def_OAIQ539Nsv002
import Theorems.hex_bf.hex_64.Thm_OAI_VelocityDetection_MachineCylinder_unique
import Theorems.hex_11.hex_cc.Thm_OAI_VelocityDetection_MildScalar_hasDerivWithinAt_globalJets

section
-- module Solutions.OAIQ539NSV.Compat
namespace OAI

/-! Compatibility with the newer Lean core OpenAI's code was written against: lemmas it uses by
names this environment (Lean 4.33.1, Mathlib 0df444a) does not have yet. Each is the
corresponding `if_pos` / `if_neg` / `dif_pos` / `dif_neg`. The `dite` forms are stated as
`dite p a b`, not with the `if hp : p then …` notation: its eta-expanded lambdas form is a higher-order pattern
that `rw` cannot find (DepthThree, PeriodicTiling 2026-10-25). -/
section OAICompat434
theorem ite_eq_right {α : Sort _} {c : Prop} {_ : Decidable c} {a b : α} (h : ¬c) :
    (if c then a else b) = b := if_neg h
end OAICompat434

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_Model
attribute [-instance] _root_.OAI.VelocityDetection.TailSpace.Jets.instCompleteSpaceSubtypeDataMemSubmoduleRealCompatibleJets _root_.OAI.VelocityDetection.TailSpace.Jets.instNormedAddCommGroupSubtypeDataMemSubmoduleRealCompatibleJets _root_.OAI.VelocityDetection.TailSpace.Jets.instNormedSpaceRealSubtypeDataMemSubmoduleCompatibleJets _root_.OAI.VelocityDetection.TailSpace.instCompleteSpaceSubtypeProdZeroAtInftyContinuousMapCoordRealAEEqFunVolumeMemAddSubgroupLpOfNatENNRealSubmoduleCompatible
attribute [-simp] _root_.OAI.VelocityDetection.Cylinder.join_split _root_.OAI.VelocityDetection.HeatKernels.integral_kernel _root_.OAI.VelocityDetection.HeatKernels.integral_normal _root_.OAI.VelocityDetection.HeatKernels.normal_two_neg _root_.OAI.VelocityDetection.JointCalculus.horizontalLinear_apply _root_.OAI.VelocityDetection.JointCalculus.projection_apply _root_.OAI.VelocityDetection.MildScalar.SupportedData.curve_apply _root_.OAI.VelocityDetection.MildScalar.SupportedData.jets_value _root_.OAI.VelocityDetection.MildScalar.driftKernel_apply _root_.OAI.VelocityDetection.MildScalar.extend_lowerCurve _root_.OAI.VelocityDetection.MildScalar.lowerCurve_apply _root_.OAI.VelocityDetection.MildScalar.shortCurve_apply _root_.OAI.VelocityDetection.MildScalar.valueTailL_apply _root_.OAI.VelocityDetection.Observation.horizontal_join _root_.OAI.VelocityDetection.PeriodicMild.PeriodicData.jets_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.averageL_apply _root_.OAI.VelocityDetection.PeriodicSpace.Jets.average_zero_scale _root_.OAI.VelocityDetection.PeriodicSpace.Jets.differentiate_average _root_.OAI.VelocityDetection.PeriodicSpace.Jets.differentiate_translate _root_.OAI.VelocityDetection.PeriodicSpace.Jets.evaluate_apply _root_.OAI.VelocityDetection.PeriodicSpace.Jets.glue_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_smul _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_zero _root_.OAI.VelocityDetection.PeriodicSpace.Jets.norm_translate _root_.OAI.VelocityDetection.PeriodicSpace.Jets.restrict_ofPeriodicCurve _root_.OAI.VelocityDetection.PeriodicSpace.Jets.restrict_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_entry _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_zero _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofPeriodicCurve _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofSmoothPeriodic _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofValue _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_product _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_smul _root_.OAI.VelocityDetection.PeriodicSpace.Jets.wordPartial_cons _root_.OAI.VelocityDetection.PeriodicSpace.Jets.wordPartial_nil _root_.OAI.VelocityDetection.PeriodicSpace.cover_add _root_.OAI.VelocityDetection.PeriodicSpace.cover_sub _root_.OAI.VelocityDetection.PeriodicSpace.cover_zero _root_.OAI.VelocityDetection.PeriodicSpace.mul_apply _root_.OAI.VelocityDetection.PeriodicSpace.norm_realLift _root_.OAI.VelocityDetection.PeriodicSpace.norm_translate _root_.OAI.VelocityDetection.PeriodicSpace.realLift_add _root_.OAI.VelocityDetection.PeriodicSpace.realLift_apply _root_.OAI.VelocityDetection.PeriodicSpace.realLift_neg _root_.OAI.VelocityDetection.PeriodicSpace.realLift_ofPeriodic _root_.OAI.VelocityDetection.PeriodicSpace.realLift_smul _root_.OAI.VelocityDetection.PeriodicSpace.realLift_sub _root_.OAI.VelocityDetection.PeriodicSpace.realLift_zero _root_.OAI.VelocityDetection.PeriodicSpace.translate_add _root_.OAI.VelocityDetection.PeriodicSpace.translate_apply _root_.OAI.VelocityDetection.PeriodicSpace.translate_zero _root_.OAI.VelocityDetection.Periodization.lattice_add _root_.OAI.VelocityDetection.Periodization.lattice_zero _root_.OAI.VelocityDetection.RoutingArray.driftData_scalar _root_.OAI.VelocityDetection.SmoothProfiles.impulseData_scalar _root_.OAI.VelocityDetection.TailSpace.Jets.averageL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.average_zero_scale _root_.OAI.VelocityDetection.TailSpace.Jets.differentiateL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_average _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_entry _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_heat _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_translate _root_.OAI.VelocityDetection.TailSpace.Jets.entry_ofSmoothCompact _root_.OAI.VelocityDetection.TailSpace.Jets.evaluate_apply _root_.OAI.VelocityDetection.TailSpace.Jets.glue_value _root_.OAI.VelocityDetection.TailSpace.Jets.gradient_add _root_.OAI.VelocityDetection.TailSpace.Jets.gradient_smul _root_.OAI.VelocityDetection.TailSpace.Jets.gradient_zero _root_.OAI.VelocityDetection.TailSpace.Jets.heatExtension_of_nonneg _root_.OAI.VelocityDetection.TailSpace.Jets.heat_zero _root_.OAI.VelocityDetection.TailSpace.Jets.laplaceL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.laplace_heat _root_.OAI.VelocityDetection.TailSpace.Jets.norm_translate _root_.OAI.VelocityDetection.TailSpace.Jets.productL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.restrictL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_entry _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_product _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_restrict _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_value _root_.OAI.VelocityDetection.TailSpace.Jets.translate_add _root_.OAI.VelocityDetection.TailSpace.Jets.translate_entry _root_.OAI.VelocityDetection.TailSpace.Jets.translate_value _root_.OAI.VelocityDetection.TailSpace.Jets.translate_zero _root_.OAI.VelocityDetection.TailSpace.Jets.value_add _root_.OAI.VelocityDetection.TailSpace.Jets.value_ofSmoothCompact _root_.OAI.VelocityDetection.TailSpace.Jets.value_ofSupportedCurve _root_.OAI.VelocityDetection.TailSpace.Jets.value_ofValue _root_.OAI.VelocityDetection.TailSpace.Jets.value_product _root_.OAI.VelocityDetection.TailSpace.Jets.value_smul _root_.OAI.VelocityDetection.TailSpace.Jets.wordPartial_cons _root_.OAI.VelocityDetection.TailSpace.Jets.wordPartial_nil _root_.OAI.VelocityDetection.TailSpace.eval_apply _root_.OAI.VelocityDetection.TailSpace.mul_apply _root_.OAI.VelocityDetection.TailSpace.norm_translate _root_.OAI.VelocityDetection.TailSpace.ofCompact_apply _root_.OAI.VelocityDetection.TailSpace.toC0_apply _root_.OAI.VelocityDetection.TailSpace.toL1_apply _root_.OAI.VelocityDetection.TailSpace.translate_add _root_.OAI.VelocityDetection.TailSpace.translate_apply _root_.OAI.VelocityDetection.TailSpace.translate_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection
open scoped BigOperators Topology ContDiff
open Set Function Filter

theorem triangular_reduction (ν : ℝ) (a : VectorField 2) (w h : ScalarField 2)
    (ha : ∀ t, 0 ≤ t → ∀ x, divergence a t x = 0)
    (hw : ∀ t, 0 ≤ t → ∀ x,
      timeD w t x + advection a w t x = ν * laplacian w t x + h t x)
    (ha0 : ∀ x, a 0 x = 0) (hw0 : ∀ x, w 0 x = 0) :
    NavierStokes ν (liftVelocity a w) 0 (triangularForce ν a h) := by
  refine ⟨?_, ?_, ?_⟩
  · intro t ht x i
    fin_cases i
    · change timeD (liftScalar (fun s y => a s y 0)) t x +
          advection (liftVelocity a w) (liftScalar (fun s y => a s y 0)) t x =
          -spatialD 0 0 t x + ν * laplacian (liftScalar (fun s y => a s y 0)) t x +
            horizontalResidual ν a t (horizontal x) 0
      simp only [timeD_lift, spatialD_zero, advection_lift, laplacian_lift]
      simp [liftScalar, horizontalResidual]
    · change timeD (liftScalar (fun s y => a s y 1)) t x +
          advection (liftVelocity a w) (liftScalar (fun s y => a s y 1)) t x =
          -spatialD 1 0 t x + ν * laplacian (liftScalar (fun s y => a s y 1)) t x +
            horizontalResidual ν a t (horizontal x) 1
      simp only [timeD_lift, spatialD_zero, advection_lift, laplacian_lift]
      simp [liftScalar, horizontalResidual]
    · change timeD (liftScalar w) t x +
          advection (liftVelocity a w) (liftScalar w) t x =
          -spatialD 2 0 t x + ν * laplacian (liftScalar w) t x + h t (horizontal x)
      simpa only [timeD_lift, advection_lift, laplacian_lift, spatialD_zero,
        Pi.zero_apply, neg_zero, zero_add, liftScalar] using hw t ht (horizontal x)
  · intro t ht x
    simpa only [divergence_lift, liftScalar] using ha t ht (horizontal x)
  · intro x
    ext i
    fin_cases i <;> simp [liftVelocity, ha0, hw0]

end VelocityDetection
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_SmoothProfiles
attribute [-instance] _root_.OAI.VelocityDetection.TailSpace.Jets.instCompleteSpaceSubtypeDataMemSubmoduleRealCompatibleJets _root_.OAI.VelocityDetection.TailSpace.Jets.instNormedAddCommGroupSubtypeDataMemSubmoduleRealCompatibleJets _root_.OAI.VelocityDetection.TailSpace.Jets.instNormedSpaceRealSubtypeDataMemSubmoduleCompatibleJets _root_.OAI.VelocityDetection.TailSpace.instCompleteSpaceSubtypeProdZeroAtInftyContinuousMapCoordRealAEEqFunVolumeMemAddSubgroupLpOfNatENNRealSubmoduleCompatible
attribute [-simp] _root_.OAI.VelocityDetection.Cylinder.join_split _root_.OAI.VelocityDetection.Effective.Recipe.eval_step _root_.OAI.VelocityDetection.HeatKernels.integral_kernel _root_.OAI.VelocityDetection.HeatKernels.integral_normal _root_.OAI.VelocityDetection.HeatKernels.normal_two_neg _root_.OAI.VelocityDetection.JointCalculus.horizontalLinear_apply _root_.OAI.VelocityDetection.JointCalculus.projection_apply _root_.OAI.VelocityDetection.MildScalar.SupportedData.curve_apply _root_.OAI.VelocityDetection.MildScalar.SupportedData.jets_value _root_.OAI.VelocityDetection.MildScalar.driftKernel_apply _root_.OAI.VelocityDetection.MildScalar.extend_lowerCurve _root_.OAI.VelocityDetection.MildScalar.lowerCurve_apply _root_.OAI.VelocityDetection.MildScalar.shortCurve_apply _root_.OAI.VelocityDetection.MildScalar.valueTailL_apply _root_.OAI.VelocityDetection.Observation.horizontal_join _root_.OAI.VelocityDetection.PeriodicMild.PeriodicData.jets_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.averageL_apply _root_.OAI.VelocityDetection.PeriodicSpace.Jets.average_zero_scale _root_.OAI.VelocityDetection.PeriodicSpace.Jets.differentiate_average _root_.OAI.VelocityDetection.PeriodicSpace.Jets.differentiate_translate _root_.OAI.VelocityDetection.PeriodicSpace.Jets.evaluate_apply _root_.OAI.VelocityDetection.PeriodicSpace.Jets.glue_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_smul _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_zero _root_.OAI.VelocityDetection.PeriodicSpace.Jets.norm_translate _root_.OAI.VelocityDetection.PeriodicSpace.Jets.restrict_ofPeriodicCurve _root_.OAI.VelocityDetection.PeriodicSpace.Jets.restrict_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_entry _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_zero _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofPeriodicCurve _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofSmoothPeriodic _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofValue _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_product _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_smul _root_.OAI.VelocityDetection.PeriodicSpace.Jets.wordPartial_cons _root_.OAI.VelocityDetection.PeriodicSpace.Jets.wordPartial_nil _root_.OAI.VelocityDetection.PeriodicSpace.cover_add _root_.OAI.VelocityDetection.PeriodicSpace.cover_sub _root_.OAI.VelocityDetection.PeriodicSpace.cover_zero _root_.OAI.VelocityDetection.PeriodicSpace.mul_apply _root_.OAI.VelocityDetection.PeriodicSpace.norm_realLift _root_.OAI.VelocityDetection.PeriodicSpace.norm_translate _root_.OAI.VelocityDetection.PeriodicSpace.realLift_add _root_.OAI.VelocityDetection.PeriodicSpace.realLift_apply _root_.OAI.VelocityDetection.PeriodicSpace.realLift_neg _root_.OAI.VelocityDetection.PeriodicSpace.realLift_ofPeriodic _root_.OAI.VelocityDetection.PeriodicSpace.realLift_smul _root_.OAI.VelocityDetection.PeriodicSpace.realLift_sub _root_.OAI.VelocityDetection.PeriodicSpace.realLift_zero _root_.OAI.VelocityDetection.PeriodicSpace.translate_add _root_.OAI.VelocityDetection.PeriodicSpace.translate_apply _root_.OAI.VelocityDetection.PeriodicSpace.translate_zero _root_.OAI.VelocityDetection.Periodization.lattice_add _root_.OAI.VelocityDetection.Periodization.lattice_zero _root_.OAI.VelocityDetection.RoutingArray.driftData_scalar _root_.OAI.VelocityDetection.SmoothProfiles.impulseData_scalar _root_.OAI.VelocityDetection.TailSpace.Jets.averageL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.average_zero_scale _root_.OAI.VelocityDetection.TailSpace.Jets.differentiateL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_average _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_entry _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_heat _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_translate _root_.OAI.VelocityDetection.TailSpace.Jets.entry_ofSmoothCompact _root_.OAI.VelocityDetection.TailSpace.Jets.evaluate_apply _root_.OAI.VelocityDetection.TailSpace.Jets.glue_value _root_.OAI.VelocityDetection.TailSpace.Jets.gradient_add _root_.OAI.VelocityDetection.TailSpace.Jets.gradient_smul _root_.OAI.VelocityDetection.TailSpace.Jets.gradient_zero _root_.OAI.VelocityDetection.TailSpace.Jets.heatExtension_of_nonneg _root_.OAI.VelocityDetection.TailSpace.Jets.heat_zero _root_.OAI.VelocityDetection.TailSpace.Jets.laplaceL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.laplace_heat _root_.OAI.VelocityDetection.TailSpace.Jets.norm_translate _root_.OAI.VelocityDetection.TailSpace.Jets.productL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.restrictL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_entry _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_product _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_restrict _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_value _root_.OAI.VelocityDetection.TailSpace.Jets.translate_add _root_.OAI.VelocityDetection.TailSpace.Jets.translate_entry _root_.OAI.VelocityDetection.TailSpace.Jets.translate_value _root_.OAI.VelocityDetection.TailSpace.Jets.translate_zero _root_.OAI.VelocityDetection.TailSpace.Jets.value_add _root_.OAI.VelocityDetection.TailSpace.Jets.value_ofSmoothCompact _root_.OAI.VelocityDetection.TailSpace.Jets.value_ofSupportedCurve _root_.OAI.VelocityDetection.TailSpace.Jets.value_ofValue _root_.OAI.VelocityDetection.TailSpace.Jets.value_product _root_.OAI.VelocityDetection.TailSpace.Jets.value_smul _root_.OAI.VelocityDetection.TailSpace.Jets.wordPartial_cons _root_.OAI.VelocityDetection.TailSpace.Jets.wordPartial_nil _root_.OAI.VelocityDetection.TailSpace.eval_apply _root_.OAI.VelocityDetection.TailSpace.mul_apply _root_.OAI.VelocityDetection.TailSpace.norm_translate _root_.OAI.VelocityDetection.TailSpace.ofCompact_apply _root_.OAI.VelocityDetection.TailSpace.toC0_apply _root_.OAI.VelocityDetection.TailSpace.toL1_apply _root_.OAI.VelocityDetection.TailSpace.translate_add _root_.OAI.VelocityDetection.TailSpace.translate_apply _root_.OAI.VelocityDetection.TailSpace.translate_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection.SmoothProfiles
open scoped BigOperators Topology ContDiff
open Set Function Filter
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ContDiff

theorem pulse_nonneg (t : ℝ) : 0 ≤ pulse t :=
  Real.smoothTransition.monotone.deriv_nonneg

theorem compactSupport_pulse : HasCompactSupport pulse :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc
    (support_pulse.trans Ioo_subset_Icc_self)

theorem integrable_pulse : Integrable pulse :=
  contDiff_pulse.continuous.integrable_of_hasCompactSupport compactSupport_pulse

theorem integral_pulse : (∫ t, pulse t) = 1 := by
  rw [← intervalIntegral.integral_eq_integral_of_support_subset
    (support_pulse.trans Ioo_subset_Ioc_self)]
  change (∫ t in (0 : ℝ)..1, deriv step t) = 1
  rw [intervalIntegral.integral_deriv_eq_sub
    (fun x _ => differentiable_step x) integrable_pulse.intervalIntegrable]
  norm_num [step]

theorem spatialPulse_nonneg (p X : Coord 2) : 0 ≤ spatialPulse p X := by
  exact Finset.prod_nonneg (fun _ _ => pulse_nonneg _)

theorem spatialPulse_support_bound (p X : Coord 2) (hX : spatialPulse p X ≠ 0) :
    ∀ i, |X i - p i| < 1 / 2 := by
  intro i
  have hi := support_pulse (Finset.prod_ne_zero_iff.mp hX i (Finset.mem_univ _))
  change 0 < X i - p i + 1 / 2 ∧ X i - p i + 1 / 2 < 1 at hi
  exact abs_lt.mpr ⟨by linarith [hi.1], by linarith [hi.2]⟩

theorem compactSupport_spatialPulse (p : Coord 2) : HasCompactSupport (spatialPulse p) :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc
    ((support_spatialPulse p).trans Ioo_subset_Icc_self)

theorem integrable_spatialPulse (p : Coord 2) : Integrable (spatialPulse p) :=
  (contDiff_spatialPulse p).continuous.integrable_of_hasCompactSupport
    (compactSupport_spatialPulse p)

theorem integral_spatialPulse (p : Coord 2) : (∫ X, spatialPulse p X) = 1 := by
  unfold spatialPulse
  change (∫ X, ∏ i : Fin 2, pulse (X i - p i + 1 / 2) ∂Measure.pi (fun _ => volume)) = 1
  rw [integral_fin_nat_prod_eq_prod (fun (i : Fin 2) (x : ℝ) => pulse (x - p i + 1 / 2))]
  have hi (i : Fin 2) : (∫ x : ℝ, pulse (x - p i + 1 / 2)) = 1 := by
    simp_rw [show ∀ x : ℝ, x - p i + 1 / 2 = x + (-p i + 1 / 2) by intro x; ring]
    rw [integral_add_right_eq_self, integral_pulse]
  simp only [hi, Finset.prod_const_one]

theorem impulse_nonneg (p X : Coord 2) (t : ℝ) : 0 ≤ impulse p t X :=
  mul_nonneg (pulse_nonneg t) (spatialPulse_nonneg p X)

theorem impulse_support_bound (p X : Coord 2) (t : ℝ) (h : impulse p t X ≠ 0) :
    0 < t ∧ t < 1 ∧ ∀ i, |X i - p i| < 1 / 2 := by
  have h' : pulse t ≠ 0 ∧ spatialPulse p X ≠ 0 := mul_ne_zero_iff.mp h
  exact ⟨(support_pulse h'.1).1, (support_pulse h'.1).2,
    spatialPulse_support_bound p X h'.2⟩

theorem integral_impulse (p : Coord 2) (t : ℝ) :
    (∫ X, impulse p t X) = deriv step t := by
  simp only [impulse, integral_const_mul, integral_spatialPulse, mul_one, pulse]

theorem impulse_zero_of_time_nonpos (p : Coord 2) {t : ℝ} (ht : t ≤ 0) :
    impulse p t = 0 := by
  ext X
  simp [impulse, pulse_zero_of_nonpos ht]

theorem impulse_zero_of_time_one_le (p : Coord 2) {t : ℝ} (ht : 1 ≤ t) :
    impulse p t = 0 := by
  ext X
  simp [impulse, pulse_zero_of_one_le ht]

end VelocityDetection.SmoothProfiles
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_SpatialDTranslate
attribute [-instance] _root_.OAI.VelocityDetection.TailSpace.Jets.instCompleteSpaceSubtypeDataMemSubmoduleRealCompatibleJets _root_.OAI.VelocityDetection.TailSpace.Jets.instNormedAddCommGroupSubtypeDataMemSubmoduleRealCompatibleJets _root_.OAI.VelocityDetection.TailSpace.Jets.instNormedSpaceRealSubtypeDataMemSubmoduleCompatibleJets _root_.OAI.VelocityDetection.TailSpace.instCompleteSpaceSubtypeProdZeroAtInftyContinuousMapCoordRealAEEqFunVolumeMemAddSubgroupLpOfNatENNRealSubmoduleCompatible
attribute [-simp] _root_.OAI.VelocityDetection.Cylinder.join_split _root_.OAI.VelocityDetection.HeatKernels.integral_kernel _root_.OAI.VelocityDetection.HeatKernels.integral_normal _root_.OAI.VelocityDetection.HeatKernels.normal_two_neg _root_.OAI.VelocityDetection.JointCalculus.horizontalLinear_apply _root_.OAI.VelocityDetection.JointCalculus.projection_apply _root_.OAI.VelocityDetection.MildScalar.SupportedData.curve_apply _root_.OAI.VelocityDetection.MildScalar.SupportedData.jets_value _root_.OAI.VelocityDetection.MildScalar.driftKernel_apply _root_.OAI.VelocityDetection.MildScalar.extend_lowerCurve _root_.OAI.VelocityDetection.MildScalar.lowerCurve_apply _root_.OAI.VelocityDetection.MildScalar.shortCurve_apply _root_.OAI.VelocityDetection.MildScalar.valueTailL_apply _root_.OAI.VelocityDetection.Observation.horizontal_join _root_.OAI.VelocityDetection.PeriodicMild.PeriodicData.jets_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.averageL_apply _root_.OAI.VelocityDetection.PeriodicSpace.Jets.average_zero_scale _root_.OAI.VelocityDetection.PeriodicSpace.Jets.differentiate_average _root_.OAI.VelocityDetection.PeriodicSpace.Jets.differentiate_translate _root_.OAI.VelocityDetection.PeriodicSpace.Jets.evaluate_apply _root_.OAI.VelocityDetection.PeriodicSpace.Jets.glue_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_smul _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_zero _root_.OAI.VelocityDetection.PeriodicSpace.Jets.norm_translate _root_.OAI.VelocityDetection.PeriodicSpace.Jets.restrict_ofPeriodicCurve _root_.OAI.VelocityDetection.PeriodicSpace.Jets.restrict_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_entry _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_zero _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofPeriodicCurve _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofSmoothPeriodic _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofValue _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_product _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_smul _root_.OAI.VelocityDetection.PeriodicSpace.Jets.wordPartial_cons _root_.OAI.VelocityDetection.PeriodicSpace.Jets.wordPartial_nil _root_.OAI.VelocityDetection.PeriodicSpace.cover_add _root_.OAI.VelocityDetection.PeriodicSpace.cover_sub _root_.OAI.VelocityDetection.PeriodicSpace.cover_zero _root_.OAI.VelocityDetection.PeriodicSpace.mul_apply _root_.OAI.VelocityDetection.PeriodicSpace.norm_realLift _root_.OAI.VelocityDetection.PeriodicSpace.norm_translate _root_.OAI.VelocityDetection.PeriodicSpace.realLift_add _root_.OAI.VelocityDetection.PeriodicSpace.realLift_apply _root_.OAI.VelocityDetection.PeriodicSpace.realLift_neg _root_.OAI.VelocityDetection.PeriodicSpace.realLift_ofPeriodic _root_.OAI.VelocityDetection.PeriodicSpace.realLift_smul _root_.OAI.VelocityDetection.PeriodicSpace.realLift_sub _root_.OAI.VelocityDetection.PeriodicSpace.realLift_zero _root_.OAI.VelocityDetection.PeriodicSpace.translate_add _root_.OAI.VelocityDetection.PeriodicSpace.translate_apply _root_.OAI.VelocityDetection.PeriodicSpace.translate_zero _root_.OAI.VelocityDetection.Periodization.lattice_add _root_.OAI.VelocityDetection.Periodization.lattice_zero _root_.OAI.VelocityDetection.RoutingArray.driftData_scalar _root_.OAI.VelocityDetection.SmoothProfiles.impulseData_scalar _root_.OAI.VelocityDetection.TailSpace.Jets.averageL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.average_zero_scale _root_.OAI.VelocityDetection.TailSpace.Jets.differentiateL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_average _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_entry _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_heat _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_translate _root_.OAI.VelocityDetection.TailSpace.Jets.entry_ofSmoothCompact _root_.OAI.VelocityDetection.TailSpace.Jets.evaluate_apply _root_.OAI.VelocityDetection.TailSpace.Jets.glue_value _root_.OAI.VelocityDetection.TailSpace.Jets.gradient_add _root_.OAI.VelocityDetection.TailSpace.Jets.gradient_smul _root_.OAI.VelocityDetection.TailSpace.Jets.gradient_zero _root_.OAI.VelocityDetection.TailSpace.Jets.heatExtension_of_nonneg _root_.OAI.VelocityDetection.TailSpace.Jets.heat_zero _root_.OAI.VelocityDetection.TailSpace.Jets.laplaceL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.laplace_heat _root_.OAI.VelocityDetection.TailSpace.Jets.norm_translate _root_.OAI.VelocityDetection.TailSpace.Jets.productL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.restrictL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_entry _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_product _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_restrict _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_value _root_.OAI.VelocityDetection.TailSpace.Jets.translate_add _root_.OAI.VelocityDetection.TailSpace.Jets.translate_entry _root_.OAI.VelocityDetection.TailSpace.Jets.translate_value _root_.OAI.VelocityDetection.TailSpace.Jets.translate_zero _root_.OAI.VelocityDetection.TailSpace.Jets.value_add _root_.OAI.VelocityDetection.TailSpace.Jets.value_ofSmoothCompact _root_.OAI.VelocityDetection.TailSpace.Jets.value_ofSupportedCurve _root_.OAI.VelocityDetection.TailSpace.Jets.value_ofValue _root_.OAI.VelocityDetection.TailSpace.Jets.value_product _root_.OAI.VelocityDetection.TailSpace.Jets.value_smul _root_.OAI.VelocityDetection.TailSpace.Jets.wordPartial_cons _root_.OAI.VelocityDetection.TailSpace.Jets.wordPartial_nil _root_.OAI.VelocityDetection.TailSpace.eval_apply _root_.OAI.VelocityDetection.TailSpace.mul_apply _root_.OAI.VelocityDetection.TailSpace.norm_translate _root_.OAI.VelocityDetection.TailSpace.ofCompact_apply _root_.OAI.VelocityDetection.TailSpace.toC0_apply _root_.OAI.VelocityDetection.TailSpace.toL1_apply _root_.OAI.VelocityDetection.TailSpace.translate_add _root_.OAI.VelocityDetection.TailSpace.translate_apply _root_.OAI.VelocityDetection.TailSpace.translate_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection
open scoped BigOperators Topology ContDiff
open Set Function Filter

theorem spatialD_translate {n : ℕ} (i : Fin n) (q : ScalarField n) (c : ℝ → Coord n) :
    spatialD i (fun t X => q t (X - c t)) = fun t X => spatialD i q t (X - c t) := by
  funext t X
  have h (s : ℝ) : update X i s - c t = update (X - c t) i (s - c t i) := by
    ext j
    by_cases hj : j = i
    · subst j; simp
    · simp [update_of_ne hj]
  simp only [spatialD, h]
  exact deriv_comp_sub_const (fun r => q t (update (X - c t) i r)) (c t i) (X i)

theorem laplacian_translate {n : ℕ} (q : ScalarField n) (c : ℝ → Coord n) (t : ℝ)
    (X : Coord n) :
    laplacian (fun t X => q t (X - c t)) t X = laplacian q t (X - c t) := by
  simp only [laplacian, spatialD_translate]

end VelocityDetection
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_SpatialCalculus
attribute [-instance] _root_.OAI.VelocityDetection.TailSpace.Jets.instCompleteSpaceSubtypeDataMemSubmoduleRealCompatibleJets _root_.OAI.VelocityDetection.TailSpace.Jets.instNormedAddCommGroupSubtypeDataMemSubmoduleRealCompatibleJets _root_.OAI.VelocityDetection.TailSpace.Jets.instNormedSpaceRealSubtypeDataMemSubmoduleCompatibleJets _root_.OAI.VelocityDetection.TailSpace.instCompleteSpaceSubtypeProdZeroAtInftyContinuousMapCoordRealAEEqFunVolumeMemAddSubgroupLpOfNatENNRealSubmoduleCompatible
attribute [-simp] _root_.OAI.VelocityDetection.Cylinder.join_split _root_.OAI.VelocityDetection.HeatKernels.integral_kernel _root_.OAI.VelocityDetection.HeatKernels.integral_normal _root_.OAI.VelocityDetection.HeatKernels.normal_two_neg _root_.OAI.VelocityDetection.JointCalculus.horizontalLinear_apply _root_.OAI.VelocityDetection.JointCalculus.projection_apply _root_.OAI.VelocityDetection.MildScalar.SupportedData.curve_apply _root_.OAI.VelocityDetection.MildScalar.SupportedData.jets_value _root_.OAI.VelocityDetection.MildScalar.driftKernel_apply _root_.OAI.VelocityDetection.MildScalar.extend_lowerCurve _root_.OAI.VelocityDetection.MildScalar.lowerCurve_apply _root_.OAI.VelocityDetection.MildScalar.shortCurve_apply _root_.OAI.VelocityDetection.MildScalar.valueTailL_apply _root_.OAI.VelocityDetection.Observation.horizontal_join _root_.OAI.VelocityDetection.PeriodicMild.PeriodicData.jets_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.averageL_apply _root_.OAI.VelocityDetection.PeriodicSpace.Jets.average_zero_scale _root_.OAI.VelocityDetection.PeriodicSpace.Jets.differentiate_average _root_.OAI.VelocityDetection.PeriodicSpace.Jets.differentiate_translate _root_.OAI.VelocityDetection.PeriodicSpace.Jets.evaluate_apply _root_.OAI.VelocityDetection.PeriodicSpace.Jets.glue_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_smul _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_zero _root_.OAI.VelocityDetection.PeriodicSpace.Jets.norm_translate _root_.OAI.VelocityDetection.PeriodicSpace.Jets.restrict_ofPeriodicCurve _root_.OAI.VelocityDetection.PeriodicSpace.Jets.restrict_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_entry _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_zero _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofPeriodicCurve _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofSmoothPeriodic _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofValue _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_product _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_smul _root_.OAI.VelocityDetection.PeriodicSpace.Jets.wordPartial_cons _root_.OAI.VelocityDetection.PeriodicSpace.Jets.wordPartial_nil _root_.OAI.VelocityDetection.PeriodicSpace.cover_add _root_.OAI.VelocityDetection.PeriodicSpace.cover_sub _root_.OAI.VelocityDetection.PeriodicSpace.cover_zero _root_.OAI.VelocityDetection.PeriodicSpace.mul_apply _root_.OAI.VelocityDetection.PeriodicSpace.norm_realLift _root_.OAI.VelocityDetection.PeriodicSpace.norm_translate _root_.OAI.VelocityDetection.PeriodicSpace.realLift_add _root_.OAI.VelocityDetection.PeriodicSpace.realLift_apply _root_.OAI.VelocityDetection.PeriodicSpace.realLift_neg _root_.OAI.VelocityDetection.PeriodicSpace.realLift_ofPeriodic _root_.OAI.VelocityDetection.PeriodicSpace.realLift_smul _root_.OAI.VelocityDetection.PeriodicSpace.realLift_sub _root_.OAI.VelocityDetection.PeriodicSpace.realLift_zero _root_.OAI.VelocityDetection.PeriodicSpace.translate_add _root_.OAI.VelocityDetection.PeriodicSpace.translate_apply _root_.OAI.VelocityDetection.PeriodicSpace.translate_zero _root_.OAI.VelocityDetection.Periodization.lattice_add _root_.OAI.VelocityDetection.Periodization.lattice_zero _root_.OAI.VelocityDetection.RoutingArray.driftData_scalar _root_.OAI.VelocityDetection.SmoothProfiles.impulseData_scalar _root_.OAI.VelocityDetection.TailSpace.Jets.averageL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.average_zero_scale _root_.OAI.VelocityDetection.TailSpace.Jets.differentiateL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_average _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_entry _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_heat _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_translate _root_.OAI.VelocityDetection.TailSpace.Jets.entry_ofSmoothCompact _root_.OAI.VelocityDetection.TailSpace.Jets.evaluate_apply _root_.OAI.VelocityDetection.TailSpace.Jets.glue_value _root_.OAI.VelocityDetection.TailSpace.Jets.gradient_add _root_.OAI.VelocityDetection.TailSpace.Jets.gradient_smul _root_.OAI.VelocityDetection.TailSpace.Jets.gradient_zero _root_.OAI.VelocityDetection.TailSpace.Jets.heatExtension_of_nonneg _root_.OAI.VelocityDetection.TailSpace.Jets.heat_zero _root_.OAI.VelocityDetection.TailSpace.Jets.laplaceL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.laplace_heat _root_.OAI.VelocityDetection.TailSpace.Jets.norm_translate _root_.OAI.VelocityDetection.TailSpace.Jets.productL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.restrictL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_entry _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_product _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_restrict _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_value _root_.OAI.VelocityDetection.TailSpace.Jets.translate_add _root_.OAI.VelocityDetection.TailSpace.Jets.translate_entry _root_.OAI.VelocityDetection.TailSpace.Jets.translate_value _root_.OAI.VelocityDetection.TailSpace.Jets.translate_zero _root_.OAI.VelocityDetection.TailSpace.Jets.value_add _root_.OAI.VelocityDetection.TailSpace.Jets.value_ofSmoothCompact _root_.OAI.VelocityDetection.TailSpace.Jets.value_ofSupportedCurve _root_.OAI.VelocityDetection.TailSpace.Jets.value_ofValue _root_.OAI.VelocityDetection.TailSpace.Jets.value_product _root_.OAI.VelocityDetection.TailSpace.Jets.value_smul _root_.OAI.VelocityDetection.TailSpace.Jets.wordPartial_cons _root_.OAI.VelocityDetection.TailSpace.Jets.wordPartial_nil _root_.OAI.VelocityDetection.TailSpace.eval_apply _root_.OAI.VelocityDetection.TailSpace.mul_apply _root_.OAI.VelocityDetection.TailSpace.norm_translate _root_.OAI.VelocityDetection.TailSpace.ofCompact_apply _root_.OAI.VelocityDetection.TailSpace.toC0_apply _root_.OAI.VelocityDetection.TailSpace.toL1_apply _root_.OAI.VelocityDetection.TailSpace.translate_add _root_.OAI.VelocityDetection.TailSpace.translate_apply _root_.OAI.VelocityDetection.TailSpace.translate_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection.SpatialCalculus
open scoped BigOperators Topology ContDiff
open Set Function Filter
open MeasureTheory

theorem continuous_partialD {n : ℕ} (i : Fin n) {f : Coord n → ℝ}
    (hf : ContDiff ℝ 1 f) : Continuous (partialD i f) := by
  have heq : partialD i f = fun X => fderiv ℝ f X (Pi.single i 1) :=
    funext (partialD_eq_fderiv i (hf.differentiable (by norm_num)))
  rw [heq]
  exact (hf.continuous_fderiv (by norm_num)).clm_apply continuous_const

theorem contDiff_partialD {n : ℕ} (i : Fin n) {f : Coord n → ℝ}
    (hf : ContDiff ℝ 2 f) : ContDiff ℝ 1 (partialD i f) := by
  have heq : partialD i f = fun X => fderiv ℝ f X (Pi.single i 1) :=
    funext (partialD_eq_fderiv i (hf.differentiable (by norm_num)))
  rw [heq]
  exact (hf.fderiv_right (show (1 : ℕ∞ω) + 1 ≤ 2 by norm_num)).clm_apply contDiff_const

theorem partialD_mul {n : ℕ} (i : Fin n) {f g : Coord n → ℝ}
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (X : Coord n) :
    partialD i (fun Y => f Y * g Y) X = partialD i f X * g X + f X * partialD i g X := by
  change partialD i (f * g) X = _
  simp only [partialD_eq_fderiv i (hf.mul hg), partialD_eq_fderiv i hf,
    partialD_eq_fderiv i hg]
  change fderiv ℝ (f * g) X (Pi.single i 1) = _
  rw [fderiv_mul (hf X) (hg X)]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

theorem continuous_laplacian {n : ℕ} {f : Coord n → ℝ}
    (hf : ContDiff ℝ 2 f) : Continuous (laplacian (fun _ => f) 0) := by
  exact continuous_finsetSum Finset.univ
    (fun i _ => continuous_partialD i (contDiff_partialD i hf))

theorem integral_mul_partialD {n : ℕ} (i : Fin n) {f g : Coord n → ℝ}
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (hfc : HasCompactSupport f) :
    (∫ X, f X * partialD i g X) = -(∫ X, partialD i f X * g X) := by
  have hdf := hf.differentiable (by norm_num)
  have hdg := hg.differentiable (by norm_num)
  have hfc' := compactSupport_partialD i hdf hfc
  have hifg : Integrable (fun X => f X * g X) :=
    (hf.continuous.mul hg.continuous).integrable_of_hasCompactSupport hfc.mul_right
  have hif'g : Integrable (fun X => partialD i f X * g X) :=
    ((continuous_partialD i hf).mul hg.continuous).integrable_of_hasCompactSupport hfc'.mul_right
  have hifg' : Integrable (fun X => f X * partialD i g X) :=
    (hf.continuous.mul (continuous_partialD i hg)).integrable_of_hasCompactSupport hfc.mul_right
  simp_rw [partialD_eq_fderiv i hdf, partialD_eq_fderiv i hdg] at hif'g hifg' ⊢
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable hif'g hifg' hifg
    (fun X _ => hdf X) (fun X _ => hdg X)

theorem integral_mul_partialD_twice {n : ℕ} (i : Fin n) {f g : Coord n → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (hfc : HasCompactSupport f) :
    (∫ X, f X * partialD i (partialD i g) X) =
      ∫ X, partialD i (partialD i f) X * g X := by
  have hf1 := hf.of_le (show (1 : ℕ∞ω) ≤ 2 by norm_num)
  have hg1 := hg.of_le (show (1 : ℕ∞ω) ≤ 2 by norm_num)
  rw [integral_mul_partialD i hf1 (contDiff_partialD i hg) hfc]
  rw [integral_mul_partialD i (contDiff_partialD i hf) hg1
    (compactSupport_partialD i (hf.differentiable (by norm_num)) hfc), neg_neg]

theorem integral_mul_laplacian {n : ℕ} {f g : Coord n → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (hfc : HasCompactSupport f) :
    (∫ X, f X * laplacian (fun _ => g) 0 X) =
      ∫ X, laplacian (fun _ => f) 0 X * g X := by
  have hdf := hf.differentiable (by norm_num)
  have hf' (i : Fin n) := contDiff_partialD i hf
  have hg' (i : Fin n) := contDiff_partialD i hg
  have hi (i : Fin n) : Integrable (fun X => f X * partialD i (partialD i g) X) :=
    (hf.continuous.mul (continuous_partialD i (hg' i))).integrable_of_hasCompactSupport hfc.mul_right
  have hj (i : Fin n) : Integrable (fun X => partialD i (partialD i f) X * g X) :=
    ((continuous_partialD i (hf' i)).mul hg.continuous).integrable_of_hasCompactSupport
      (compactSupport_partialD i ((hf' i).differentiable (by norm_num))
        (compactSupport_partialD i hdf hfc)).mul_right
  change (∫ X, f X * ∑ i : Fin n, partialD i (partialD i g) X) =
    ∫ X, (∑ i : Fin n, partialD i (partialD i f) X) * g X
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [integral_finsetSum _ (fun i _ => hi i), integral_finsetSum _ (fun i _ => hj i)]
  exact Finset.sum_congr rfl (fun i _ => integral_mul_partialD_twice i hf hg hfc)

theorem integral_mul_transport {n : ℕ} {f g : Coord n → ℝ} {a : Coord n → Coord n}
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (ha : ∀ i, ContDiff ℝ 1 (fun X => a X i)) (hfc : HasCompactSupport f)
    (hdiv : ∀ X, (∑ i, partialD i (fun Y => a Y i) X) = 0) :
    (∫ X, f X * (∑ i, a X i * partialD i g X)) =
      -(∫ X, (∑ i, a X i * partialD i f X) * g X) := by
  have hdf := hf.differentiable (by norm_num)
  have hi (i : Fin n) : Integrable (fun X => f X * (a X i * partialD i g X)) :=
    (hf.continuous.mul ((ha i).continuous.mul (continuous_partialD i hg))).integrable_of_hasCompactSupport
      hfc.mul_right
  have hj (i : Fin n) : Integrable (fun X =>
      (partialD i f X * a X i + f X * partialD i (fun Y => a Y i) X) * g X) :=
    (((continuous_partialD i hf).mul (ha i).continuous).add
      (hf.continuous.mul (continuous_partialD i (ha i)))).mul hg.continuous
      |>.integrable_of_hasCompactSupport
        (((compactSupport_partialD i hdf hfc).mul_right).add hfc.mul_right).mul_right
  have hparts (i : Fin n) : (∫ X, f X * (a X i * partialD i g X)) =
      -(∫ X, (partialD i f X * a X i + f X * partialD i (fun Y => a Y i) X) * g X) := by
    simpa only [partialD_mul i hdf ((ha i).differentiable (by norm_num)), mul_assoc] using
      integral_mul_partialD i (hf.mul (ha i)) hg hfc.mul_right
  calc
    _ = ∑ i, ∫ X, f X * (a X i * partialD i g X) := by
      simp_rw [Finset.mul_sum]
      exact integral_finsetSum _ (fun i _ => hi i)
    _ = -(∫ X, ∑ i,
        (partialD i f X * a X i + f X * partialD i (fun Y => a Y i) X) * g X) := by
      simp_rw [hparts]
      rw [integral_finsetSum _ (fun i _ => hj i), Finset.sum_neg_distrib]
    _ = _ := by
      congr 1
      apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro X
      dsimp only
      rw [← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.mul_sum, hdiv X, mul_zero, add_zero]
      congr 1
      exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)

theorem weak_scalar_equation {n : ℕ} {φ ρ r g : Coord n → ℝ}
    {a : Coord n → Coord n} {ν : ℝ}
    (hφ : ContDiff ℝ 2 φ) (hφc : HasCompactSupport φ)
    (hρ : ContDiff ℝ 2 ρ) (hg : Continuous g)
    (ha : ∀ i, ContDiff ℝ 1 (fun X => a X i))
    (hdiv : ∀ X, (∑ i, partialD i (fun Y => a Y i) X) = 0)
    (heq : ∀ X, r X + (∑ i, a X i * partialD i ρ X) =
      ν * laplacian (fun _ => ρ) 0 X + g X) :
    (∫ X, φ X * r X) = (∫ X, (∑ i, a X i * partialD i φ X) * ρ X) +
      ν * (∫ X, laplacian (fun _ => φ) 0 X * ρ X) + ∫ X, φ X * g X := by
  have hφ1 := hφ.of_le (show (1 : ℕ∞ω) ≤ 2 by norm_num)
  have hρ1 := hρ.of_le (show (1 : ℕ∞ω) ≤ 2 by norm_num)
  have hd : Integrable (fun X => φ X * laplacian (fun _ => ρ) 0 X) :=
    (hφ.continuous.mul (continuous_laplacian hρ)).integrable_of_hasCompactSupport hφc.mul_right
  have hs : Integrable (fun X => φ X * g X) :=
    (hφ.continuous.mul hg).integrable_of_hasCompactSupport hφc.mul_right
  have haρ : Continuous (fun X => ∑ i, a X i * partialD i ρ X) :=
    continuous_finsetSum Finset.univ
      (fun i _ => (ha i).continuous.mul (continuous_partialD i hρ1))
  have ht : Integrable (fun X => φ X * (∑ i, a X i * partialD i ρ X)) :=
    (hφ.continuous.mul haρ).integrable_of_hasCompactSupport hφc.mul_right
  have hid : (∫ X, φ X * r X) =
      (∫ X, ν * (φ X * laplacian (fun _ => ρ) 0 X) + φ X * g X -
        φ X * (∑ i, a X i * partialD i ρ X)) := by
    apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro X
    have h := congrArg (φ X * ·) (heq X)
    dsimp only at h ⊢
    linear_combination h
  rw [hid, integral_sub (f := fun X => ν * (φ X * laplacian (fun _ => ρ) 0 X) + φ X * g X)
      ((hd.const_mul ν).add hs) ht,
    integral_add (hd.const_mul ν) hs, integral_const_mul,
    integral_mul_transport hφ1 hρ1 ha hφc hdiv,
    integral_mul_laplacian hφ hρ hφc]
  ring

end VelocityDetection.SpatialCalculus
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_SpatialCalculusPartialDComm
attribute [-instance] _root_.OAI.VelocityDetection.TailSpace.Jets.instCompleteSpaceSubtypeDataMemSubmoduleRealCompatibleJets _root_.OAI.VelocityDetection.TailSpace.Jets.instNormedAddCommGroupSubtypeDataMemSubmoduleRealCompatibleJets _root_.OAI.VelocityDetection.TailSpace.Jets.instNormedSpaceRealSubtypeDataMemSubmoduleCompatibleJets _root_.OAI.VelocityDetection.TailSpace.instCompleteSpaceSubtypeProdZeroAtInftyContinuousMapCoordRealAEEqFunVolumeMemAddSubgroupLpOfNatENNRealSubmoduleCompatible
attribute [-simp] _root_.OAI.VelocityDetection.Cylinder.join_split _root_.OAI.VelocityDetection.HeatKernels.integral_kernel _root_.OAI.VelocityDetection.HeatKernels.integral_normal _root_.OAI.VelocityDetection.HeatKernels.normal_two_neg _root_.OAI.VelocityDetection.JointCalculus.horizontalLinear_apply _root_.OAI.VelocityDetection.JointCalculus.projection_apply _root_.OAI.VelocityDetection.MildScalar.SupportedData.curve_apply _root_.OAI.VelocityDetection.MildScalar.SupportedData.jets_value _root_.OAI.VelocityDetection.MildScalar.driftKernel_apply _root_.OAI.VelocityDetection.MildScalar.extend_lowerCurve _root_.OAI.VelocityDetection.MildScalar.lowerCurve_apply _root_.OAI.VelocityDetection.MildScalar.shortCurve_apply _root_.OAI.VelocityDetection.MildScalar.valueTailL_apply _root_.OAI.VelocityDetection.Observation.horizontal_join _root_.OAI.VelocityDetection.PeriodicMild.PeriodicData.jets_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.averageL_apply _root_.OAI.VelocityDetection.PeriodicSpace.Jets.average_zero_scale _root_.OAI.VelocityDetection.PeriodicSpace.Jets.differentiate_average _root_.OAI.VelocityDetection.PeriodicSpace.Jets.differentiate_translate _root_.OAI.VelocityDetection.PeriodicSpace.Jets.evaluate_apply _root_.OAI.VelocityDetection.PeriodicSpace.Jets.glue_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_smul _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_zero _root_.OAI.VelocityDetection.PeriodicSpace.Jets.norm_translate _root_.OAI.VelocityDetection.PeriodicSpace.Jets.restrict_ofPeriodicCurve _root_.OAI.VelocityDetection.PeriodicSpace.Jets.restrict_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_entry _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_zero _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofPeriodicCurve _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofSmoothPeriodic _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofValue _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_product _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_smul _root_.OAI.VelocityDetection.PeriodicSpace.Jets.wordPartial_cons _root_.OAI.VelocityDetection.PeriodicSpace.Jets.wordPartial_nil _root_.OAI.VelocityDetection.PeriodicSpace.cover_add _root_.OAI.VelocityDetection.PeriodicSpace.cover_sub _root_.OAI.VelocityDetection.PeriodicSpace.cover_zero _root_.OAI.VelocityDetection.PeriodicSpace.mul_apply _root_.OAI.VelocityDetection.PeriodicSpace.norm_realLift _root_.OAI.VelocityDetection.PeriodicSpace.norm_translate _root_.OAI.VelocityDetection.PeriodicSpace.realLift_add _root_.OAI.VelocityDetection.PeriodicSpace.realLift_apply _root_.OAI.VelocityDetection.PeriodicSpace.realLift_neg _root_.OAI.VelocityDetection.PeriodicSpace.realLift_ofPeriodic _root_.OAI.VelocityDetection.PeriodicSpace.realLift_smul _root_.OAI.VelocityDetection.PeriodicSpace.realLift_sub _root_.OAI.VelocityDetection.PeriodicSpace.realLift_zero _root_.OAI.VelocityDetection.PeriodicSpace.translate_add _root_.OAI.VelocityDetection.PeriodicSpace.translate_apply _root_.OAI.VelocityDetection.PeriodicSpace.translate_zero _root_.OAI.VelocityDetection.Periodization.lattice_add _root_.OAI.VelocityDetection.Periodization.lattice_zero _root_.OAI.VelocityDetection.RoutingArray.driftData_scalar _root_.OAI.VelocityDetection.SmoothProfiles.impulseData_scalar _root_.OAI.VelocityDetection.TailSpace.Jets.averageL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.average_zero_scale _root_.OAI.VelocityDetection.TailSpace.Jets.differentiateL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_average _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_entry _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_heat _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_translate _root_.OAI.VelocityDetection.TailSpace.Jets.entry_ofSmoothCompact _root_.OAI.VelocityDetection.TailSpace.Jets.evaluate_apply _root_.OAI.VelocityDetection.TailSpace.Jets.glue_value _root_.OAI.VelocityDetection.TailSpace.Jets.gradient_add _root_.OAI.VelocityDetection.TailSpace.Jets.gradient_smul _root_.OAI.VelocityDetection.TailSpace.Jets.gradient_zero _root_.OAI.VelocityDetection.TailSpace.Jets.heatExtension_of_nonneg _root_.OAI.VelocityDetection.TailSpace.Jets.heat_zero _root_.OAI.VelocityDetection.TailSpace.Jets.laplaceL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.laplace_heat _root_.OAI.VelocityDetection.TailSpace.Jets.norm_translate _root_.OAI.VelocityDetection.TailSpace.Jets.productL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.restrictL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_entry _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_product _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_restrict _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_value _root_.OAI.VelocityDetection.TailSpace.Jets.translate_add _root_.OAI.VelocityDetection.TailSpace.Jets.translate_entry _root_.OAI.VelocityDetection.TailSpace.Jets.translate_value _root_.OAI.VelocityDetection.TailSpace.Jets.translate_zero _root_.OAI.VelocityDetection.TailSpace.Jets.value_add _root_.OAI.VelocityDetection.TailSpace.Jets.value_ofSmoothCompact _root_.OAI.VelocityDetection.TailSpace.Jets.value_ofSupportedCurve _root_.OAI.VelocityDetection.TailSpace.Jets.value_ofValue _root_.OAI.VelocityDetection.TailSpace.Jets.value_product _root_.OAI.VelocityDetection.TailSpace.Jets.value_smul _root_.OAI.VelocityDetection.TailSpace.Jets.wordPartial_cons _root_.OAI.VelocityDetection.TailSpace.Jets.wordPartial_nil _root_.OAI.VelocityDetection.TailSpace.eval_apply _root_.OAI.VelocityDetection.TailSpace.mul_apply _root_.OAI.VelocityDetection.TailSpace.norm_translate _root_.OAI.VelocityDetection.TailSpace.ofCompact_apply _root_.OAI.VelocityDetection.TailSpace.toC0_apply _root_.OAI.VelocityDetection.TailSpace.toL1_apply _root_.OAI.VelocityDetection.TailSpace.translate_add _root_.OAI.VelocityDetection.TailSpace.translate_apply _root_.OAI.VelocityDetection.TailSpace.translate_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection.SpatialCalculus
open scoped BigOperators Topology ContDiff
open Set Function Filter
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ContDiff

theorem partialD_comm {n : ℕ} {f : Coord n → ℝ} (hf : ContDiff ℝ 2 f)
    (i j : Fin n) (X : Coord n) :
    partialD i (partialD j f) X = partialD j (partialD i f) X := by
  have heq (k : Fin n) : partialD k f = fun Y => fderiv ℝ f Y (Pi.single k 1) :=
    funext (partialD_eq_fderiv k (hf.differentiable (by norm_num)))
  have hd : Differentiable ℝ (fderiv ℝ f) :=
    (hf.fderiv_right (show (1 : ℕ∞ω) + 1 ≤ 2 by norm_num)).differentiable (by norm_num)
  have hij (a b : Fin n) : partialD a (partialD b f) X =
      fderiv ℝ (fderiv ℝ f) X (Pi.single a 1) (Pi.single b 1) := by
    rw [partialD_eq_fderiv a ((contDiff_partialD b hf).differentiable (by norm_num)), heq b]
    rw [fderiv_clm_apply (hd X) (differentiableAt_const _)]
    simp
  rw [hij, hij]
  exact (hf.contDiffAt.isSymmSndFDerivAt (by norm_num [minSmoothness])).eq _ _

theorem partialD_neg {n : ℕ} (i : Fin n) (f : Coord n → ℝ) (X : Coord n) :
    partialD i (-f) X = -partialD i f X := by
  simp [partialD, spatialD]

theorem divergence_rotatedGradient {ψ : Coord 2 → ℝ} (hψ : ContDiff ℝ 2 ψ)
    (X : Coord 2) :
    divergence (fun _ => rotatedGradient ψ) 0 X = 0 := by
  simp only [divergence, Fin.sum_univ_two, rotatedGradient, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  change partialD 0 (partialD 1 ψ) X + partialD 1 (-partialD 0 ψ) X = 0
  rw [partialD_neg, partialD_comm hψ 0 1]
  ring

end VelocityDetection.SpatialCalculus
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_TranslationGates
attribute [-instance] _root_.OAI.VelocityDetection.TailSpace.Jets.instCompleteSpaceSubtypeDataMemSubmoduleRealCompatibleJets _root_.OAI.VelocityDetection.TailSpace.Jets.instNormedAddCommGroupSubtypeDataMemSubmoduleRealCompatibleJets _root_.OAI.VelocityDetection.TailSpace.Jets.instNormedSpaceRealSubtypeDataMemSubmoduleCompatibleJets _root_.OAI.VelocityDetection.TailSpace.instCompleteSpaceSubtypeProdZeroAtInftyContinuousMapCoordRealAEEqFunVolumeMemAddSubgroupLpOfNatENNRealSubmoduleCompatible
attribute [-simp] _root_.OAI.VelocityDetection.Cylinder.join_split _root_.OAI.VelocityDetection.Effective.Recipe.eval_step _root_.OAI.VelocityDetection.Effective.Recipe.eval_window _root_.OAI.VelocityDetection.HeatKernels.integral_kernel _root_.OAI.VelocityDetection.HeatKernels.integral_normal _root_.OAI.VelocityDetection.HeatKernels.normal_two_neg _root_.OAI.VelocityDetection.JointCalculus.horizontalLinear_apply _root_.OAI.VelocityDetection.JointCalculus.projection_apply _root_.OAI.VelocityDetection.MildScalar.SupportedData.curve_apply _root_.OAI.VelocityDetection.MildScalar.SupportedData.jets_value _root_.OAI.VelocityDetection.MildScalar.driftKernel_apply _root_.OAI.VelocityDetection.MildScalar.extend_lowerCurve _root_.OAI.VelocityDetection.MildScalar.lowerCurve_apply _root_.OAI.VelocityDetection.MildScalar.shortCurve_apply _root_.OAI.VelocityDetection.MildScalar.valueTailL_apply _root_.OAI.VelocityDetection.Observation.horizontal_join _root_.OAI.VelocityDetection.PeriodicMild.PeriodicData.jets_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.averageL_apply _root_.OAI.VelocityDetection.PeriodicSpace.Jets.average_zero_scale _root_.OAI.VelocityDetection.PeriodicSpace.Jets.differentiate_average _root_.OAI.VelocityDetection.PeriodicSpace.Jets.differentiate_translate _root_.OAI.VelocityDetection.PeriodicSpace.Jets.evaluate_apply _root_.OAI.VelocityDetection.PeriodicSpace.Jets.glue_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_smul _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_zero _root_.OAI.VelocityDetection.PeriodicSpace.Jets.norm_translate _root_.OAI.VelocityDetection.PeriodicSpace.Jets.restrict_ofPeriodicCurve _root_.OAI.VelocityDetection.PeriodicSpace.Jets.restrict_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_entry _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_zero _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofPeriodicCurve _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofSmoothPeriodic _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofValue _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_product _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_smul _root_.OAI.VelocityDetection.PeriodicSpace.Jets.wordPartial_cons _root_.OAI.VelocityDetection.PeriodicSpace.Jets.wordPartial_nil _root_.OAI.VelocityDetection.PeriodicSpace.cover_add _root_.OAI.VelocityDetection.PeriodicSpace.cover_sub _root_.OAI.VelocityDetection.PeriodicSpace.cover_zero _root_.OAI.VelocityDetection.PeriodicSpace.mul_apply _root_.OAI.VelocityDetection.PeriodicSpace.norm_realLift _root_.OAI.VelocityDetection.PeriodicSpace.norm_translate _root_.OAI.VelocityDetection.PeriodicSpace.realLift_add _root_.OAI.VelocityDetection.PeriodicSpace.realLift_apply _root_.OAI.VelocityDetection.PeriodicSpace.realLift_neg _root_.OAI.VelocityDetection.PeriodicSpace.realLift_ofPeriodic _root_.OAI.VelocityDetection.PeriodicSpace.realLift_smul _root_.OAI.VelocityDetection.PeriodicSpace.realLift_sub _root_.OAI.VelocityDetection.PeriodicSpace.realLift_zero _root_.OAI.VelocityDetection.PeriodicSpace.translate_add _root_.OAI.VelocityDetection.PeriodicSpace.translate_apply _root_.OAI.VelocityDetection.PeriodicSpace.translate_zero _root_.OAI.VelocityDetection.Periodization.lattice_add _root_.OAI.VelocityDetection.Periodization.lattice_zero _root_.OAI.VelocityDetection.RoutingArray.driftData_scalar _root_.OAI.VelocityDetection.SmoothProfiles.impulseData_scalar _root_.OAI.VelocityDetection.TailSpace.Jets.averageL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.average_zero_scale _root_.OAI.VelocityDetection.TailSpace.Jets.differentiateL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_average _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_entry _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_heat _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_translate _root_.OAI.VelocityDetection.TailSpace.Jets.entry_ofSmoothCompact _root_.OAI.VelocityDetection.TailSpace.Jets.evaluate_apply _root_.OAI.VelocityDetection.TailSpace.Jets.glue_value _root_.OAI.VelocityDetection.TailSpace.Jets.gradient_add _root_.OAI.VelocityDetection.TailSpace.Jets.gradient_smul _root_.OAI.VelocityDetection.TailSpace.Jets.gradient_zero _root_.OAI.VelocityDetection.TailSpace.Jets.heatExtension_of_nonneg _root_.OAI.VelocityDetection.TailSpace.Jets.heat_zero _root_.OAI.VelocityDetection.TailSpace.Jets.laplaceL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.laplace_heat _root_.OAI.VelocityDetection.TailSpace.Jets.norm_translate _root_.OAI.VelocityDetection.TailSpace.Jets.productL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.restrictL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_entry _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_product _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_restrict _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_value _root_.OAI.VelocityDetection.TailSpace.Jets.translate_add _root_.OAI.VelocityDetection.TailSpace.Jets.translate_entry _root_.OAI.VelocityDetection.TailSpace.Jets.translate_value _root_.OAI.VelocityDetection.TailSpace.Jets.translate_zero _root_.OAI.VelocityDetection.TailSpace.Jets.value_add _root_.OAI.VelocityDetection.TailSpace.Jets.value_ofSmoothCompact _root_.OAI.VelocityDetection.TailSpace.Jets.value_ofSupportedCurve _root_.OAI.VelocityDetection.TailSpace.Jets.value_ofValue _root_.OAI.VelocityDetection.TailSpace.Jets.value_product _root_.OAI.VelocityDetection.TailSpace.Jets.value_smul _root_.OAI.VelocityDetection.TailSpace.Jets.wordPartial_cons _root_.OAI.VelocityDetection.TailSpace.Jets.wordPartial_nil _root_.OAI.VelocityDetection.TailSpace.eval_apply _root_.OAI.VelocityDetection.TailSpace.mul_apply _root_.OAI.VelocityDetection.TailSpace.norm_translate _root_.OAI.VelocityDetection.TailSpace.ofCompact_apply _root_.OAI.VelocityDetection.TailSpace.toC0_apply _root_.OAI.VelocityDetection.TailSpace.toL1_apply _root_.OAI.VelocityDetection.TailSpace.translate_add _root_.OAI.VelocityDetection.TailSpace.translate_apply _root_.OAI.VelocityDetection.TailSpace.translate_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection.TranslationGates
open scoped BigOperators Topology ContDiff
open Set Function Filter
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ContDiff
open SmoothProfiles SpatialCalculus

theorem window_one {s : ℝ} (hs : |s| ≤ 2) : window s = 1 := by
  have hs' := abs_le.mp hs
  simp [window, Real.smoothTransition.one_of_one_le (show (1 : ℝ) ≤ s + 3 by linarith),
    Real.smoothTransition.one_of_one_le (show (1 : ℝ) ≤ 3 - s by linarith)]

theorem windowD_zero_inside {s : ℝ} (hs : |s| ≤ 2) : windowD s = 0 := by
  have hs' := abs_le.mp hs
  simp [windowD, pulse_zero_of_one_le (show (1 : ℝ) ≤ s + 3 by linarith),
    pulse_zero_of_one_le (show (1 : ℝ) ≤ 3 - s by linarith)]

theorem divergence_field (R : ℝ) (c G X : Coord 2) :
    divergence (fun _ => field R c G) 0 X = 0 :=
  divergence_rotatedGradient (contDiff_infty.mp (contDiff_potential R c G) 2) X

theorem field_eq_velocity {R : ℝ} (hR : 0 < R) (c G X : Coord 2)
    (hX : ∀ i, |X i - c i| ≤ 2 * R) : field R c G X = G := by
  have hb (i : Fin 2) : |(X i - c i) / R| ≤ 2 := by
    rw [abs_div, abs_of_pos hR, div_le_iff₀ hR]
    exact hX i
  ext i
  fin_cases i
  · simp [field, rotatedGradient, potential_partial_one, window_one (hb 0),
      window_one (hb 1), windowD_zero_inside (hb 1)]
  · simp [field, rotatedGradient, potential_partial_zero, window_one (hb 0),
      window_one (hb 1), windowD_zero_inside (hb 0)]

theorem otherGate_zero {R : ℝ} (hR : 0 < R) (c d G X : Coord 2)
    (hsep : ∃ i, 16 * R ≤ |c i - d i|)
    (hnear : ∀ i, |X i - c i| ≤ R) : field R d G X = 0 := by
  apply field_zero_outside hR
  obtain ⟨i, hi⟩ := hsep
  refine ⟨i, ?_⟩
  have htri : |c i - d i| ≤ |X i - c i| + |X i - d i| := by
    calc
      |c i - d i| ≤ |c i - X i| + |X i - d i| := abs_sub_le _ _ _
      _ = _ := by rw [abs_sub_comm (c i) (X i)]
  linarith [hnear i]

theorem array_plateau {ι : Type*} {s : Finset ι} {R : ℝ} (hR : 0 < R)
    (c G : ι → Coord 2) (hsep : ∀ k ∈ s, ∀ l ∈ s, k ≠ l →
      ∃ i, 16 * R ≤ |c k i - c l i|) {k : ι} (hk : k ∈ s) (X : Coord 2)
    (hnear : ∀ i, |X i - c k i| ≤ R) : array s R c G X = G k := by
  classical
  unfold array
  rw [Finset.sum_eq_single k]
  · exact field_eq_velocity hR (c k) (G k) X (fun i => (hnear i).trans (by linarith))
  · intro l hl hlk
    exact otherGate_zero hR (c k) (c l) (G l) X (hsep k hk l hl hlk.symm) hnear
  · exact fun h => False.elim (h hk)

end VelocityDetection.TranslationGates
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_CenterPaths
attribute [-instance] _root_.OAI.VelocityDetection.TailSpace.Jets.instCompleteSpaceSubtypeDataMemSubmoduleRealCompatibleJets _root_.OAI.VelocityDetection.TailSpace.Jets.instNormedAddCommGroupSubtypeDataMemSubmoduleRealCompatibleJets _root_.OAI.VelocityDetection.TailSpace.Jets.instNormedSpaceRealSubtypeDataMemSubmoduleCompatibleJets _root_.OAI.VelocityDetection.TailSpace.instCompleteSpaceSubtypeProdZeroAtInftyContinuousMapCoordRealAEEqFunVolumeMemAddSubgroupLpOfNatENNRealSubmoduleCompatible
attribute [-simp] _root_.OAI.VelocityDetection.Cylinder.join_split _root_.OAI.VelocityDetection.Effective.Recipe.eval_center _root_.OAI.VelocityDetection.Effective.Recipe.eval_theta _root_.OAI.VelocityDetection.HeatKernels.integral_kernel _root_.OAI.VelocityDetection.HeatKernels.integral_normal _root_.OAI.VelocityDetection.HeatKernels.normal_two_neg _root_.OAI.VelocityDetection.JointCalculus.horizontalLinear_apply _root_.OAI.VelocityDetection.JointCalculus.projection_apply _root_.OAI.VelocityDetection.MildScalar.SupportedData.curve_apply _root_.OAI.VelocityDetection.MildScalar.SupportedData.jets_value _root_.OAI.VelocityDetection.MildScalar.driftKernel_apply _root_.OAI.VelocityDetection.MildScalar.extend_lowerCurve _root_.OAI.VelocityDetection.MildScalar.lowerCurve_apply _root_.OAI.VelocityDetection.MildScalar.shortCurve_apply _root_.OAI.VelocityDetection.MildScalar.valueTailL_apply _root_.OAI.VelocityDetection.Observation.horizontal_join _root_.OAI.VelocityDetection.PeriodicMild.PeriodicData.jets_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.averageL_apply _root_.OAI.VelocityDetection.PeriodicSpace.Jets.average_zero_scale _root_.OAI.VelocityDetection.PeriodicSpace.Jets.differentiate_average _root_.OAI.VelocityDetection.PeriodicSpace.Jets.differentiate_translate _root_.OAI.VelocityDetection.PeriodicSpace.Jets.evaluate_apply _root_.OAI.VelocityDetection.PeriodicSpace.Jets.glue_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_smul _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_zero _root_.OAI.VelocityDetection.PeriodicSpace.Jets.norm_translate _root_.OAI.VelocityDetection.PeriodicSpace.Jets.restrict_ofPeriodicCurve _root_.OAI.VelocityDetection.PeriodicSpace.Jets.restrict_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_entry _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_zero _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofPeriodicCurve _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofSmoothPeriodic _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofValue _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_product _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_smul _root_.OAI.VelocityDetection.PeriodicSpace.Jets.wordPartial_cons _root_.OAI.VelocityDetection.PeriodicSpace.Jets.wordPartial_nil _root_.OAI.VelocityDetection.PeriodicSpace.cover_add _root_.OAI.VelocityDetection.PeriodicSpace.cover_sub _root_.OAI.VelocityDetection.PeriodicSpace.cover_zero _root_.OAI.VelocityDetection.PeriodicSpace.mul_apply _root_.OAI.VelocityDetection.PeriodicSpace.norm_realLift _root_.OAI.VelocityDetection.PeriodicSpace.norm_translate _root_.OAI.VelocityDetection.PeriodicSpace.realLift_add _root_.OAI.VelocityDetection.PeriodicSpace.realLift_apply _root_.OAI.VelocityDetection.PeriodicSpace.realLift_neg _root_.OAI.VelocityDetection.PeriodicSpace.realLift_ofPeriodic _root_.OAI.VelocityDetection.PeriodicSpace.realLift_smul _root_.OAI.VelocityDetection.PeriodicSpace.realLift_sub _root_.OAI.VelocityDetection.PeriodicSpace.realLift_zero _root_.OAI.VelocityDetection.PeriodicSpace.translate_add _root_.OAI.VelocityDetection.PeriodicSpace.translate_apply _root_.OAI.VelocityDetection.PeriodicSpace.translate_zero _root_.OAI.VelocityDetection.Periodization.lattice_add _root_.OAI.VelocityDetection.Periodization.lattice_zero _root_.OAI.VelocityDetection.RoutingArray.driftData_scalar _root_.OAI.VelocityDetection.SmoothProfiles.impulseData_scalar _root_.OAI.VelocityDetection.TailSpace.Jets.averageL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.average_zero_scale _root_.OAI.VelocityDetection.TailSpace.Jets.differentiateL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_average _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_entry _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_heat _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_translate _root_.OAI.VelocityDetection.TailSpace.Jets.entry_ofSmoothCompact _root_.OAI.VelocityDetection.TailSpace.Jets.evaluate_apply _root_.OAI.VelocityDetection.TailSpace.Jets.glue_value _root_.OAI.VelocityDetection.TailSpace.Jets.gradient_add _root_.OAI.VelocityDetection.TailSpace.Jets.gradient_smul _root_.OAI.VelocityDetection.TailSpace.Jets.gradient_zero _root_.OAI.VelocityDetection.TailSpace.Jets.heatExtension_of_nonneg _root_.OAI.VelocityDetection.TailSpace.Jets.heat_zero _root_.OAI.VelocityDetection.TailSpace.Jets.laplaceL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.laplace_heat _root_.OAI.VelocityDetection.TailSpace.Jets.norm_translate _root_.OAI.VelocityDetection.TailSpace.Jets.productL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.restrictL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_entry _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_product _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_restrict _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_value _root_.OAI.VelocityDetection.TailSpace.Jets.translate_add _root_.OAI.VelocityDetection.TailSpace.Jets.translate_entry _root_.OAI.VelocityDetection.TailSpace.Jets.translate_value _root_.OAI.VelocityDetection.TailSpace.Jets.translate_zero _root_.OAI.VelocityDetection.TailSpace.Jets.value_add _root_.OAI.VelocityDetection.TailSpace.Jets.value_ofSmoothCompact _root_.OAI.VelocityDetection.TailSpace.Jets.value_ofSupportedCurve _root_.OAI.VelocityDetection.TailSpace.Jets.value_ofValue _root_.OAI.VelocityDetection.TailSpace.Jets.value_product _root_.OAI.VelocityDetection.TailSpace.Jets.value_smul _root_.OAI.VelocityDetection.TailSpace.Jets.wordPartial_cons _root_.OAI.VelocityDetection.TailSpace.Jets.wordPartial_nil _root_.OAI.VelocityDetection.TailSpace.eval_apply _root_.OAI.VelocityDetection.TailSpace.mul_apply _root_.OAI.VelocityDetection.TailSpace.norm_translate _root_.OAI.VelocityDetection.TailSpace.ofCompact_apply _root_.OAI.VelocityDetection.TailSpace.toC0_apply _root_.OAI.VelocityDetection.TailSpace.toL1_apply _root_.OAI.VelocityDetection.TailSpace.translate_add _root_.OAI.VelocityDetection.TailSpace.translate_apply _root_.OAI.VelocityDetection.TailSpace.translate_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection.CenterPaths
open scoped BigOperators Topology ContDiff
open Set Function Filter
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ContDiff
open scoped Topology ContDiff BigOperators
open SmoothProfiles

theorem center_first_slot {a T S S' σ t : ℝ} (k l : ℕ)
    (ht : 3 * (t - a) / T ≤ 1) :
    center a T S S' σ k l t 0 = S * k := by
  have h1 : theta a T 1 t = 0 := ramp_zero (by norm_num only [Nat.cast_ofNat, Nat.cast_zero] <;> linarith)
  simp [center, h1]

theorem center_second_slot {a T S S' σ t : ℝ} (k l : ℕ)
    (ht : 1 ≤ 3 * (t - a) / T) (ht' : 3 * (t - a) / T ≤ 2) :
    center a T S S' σ k l t 1 = privateRow S k := by
  have h0 : theta a T 0 t = 1 := ramp_one (by norm_num only [Nat.cast_ofNat, Nat.cast_zero] <;> linarith)
  have h2 : theta a T 2 t = 0 := ramp_zero (by norm_num only [Nat.cast_ofNat, Nat.cast_zero] <;> linarith)
  simp [center, h0, h2]

theorem center_third_slot {a T S S' σ t : ℝ} (k l : ℕ)
    (ht : 2 ≤ 3 * (t - a) / T) :
    center a T S S' σ k l t 0 = S' * l := by
  have h1 : theta a T 1 t = 1 := ramp_one (by norm_num only [Nat.cast_ofNat, Nat.cast_zero] <;> linarith)
  simp [center, h1]

theorem nat_gap {k l : ℕ} (hkl : k ≠ l) : (1 : ℝ) ≤ |(k : ℝ) - l| := by
  rcases lt_or_gt_of_ne hkl with h | h
  · have h' : (k : ℝ) + 1 ≤ l := by exact_mod_cast Nat.succ_le_of_lt h
    exact le_abs.mpr (Or.inr (by linarith))
  · have h' : (l : ℝ) + 1 ≤ k := by exact_mod_cast Nat.succ_le_of_lt h
    exact le_abs.mpr (Or.inl (by linarith))

theorem scaled_nat_gap {S : ℝ} (hS : 0 ≤ S) {k l : ℕ} (hkl : k ≠ l) :
    S ≤ |S * k - S * l| := by
  rw [← mul_sub, abs_mul, abs_of_nonneg hS]
  simpa using mul_le_mul_of_nonneg_left (nat_gap hkl) hS

theorem separated {S S' : ℝ} (hS : 0 ≤ S) (hSS : S ≤ S')
    (a T σ τ t : ℝ) {k l k' l' : ℕ} (hkl : k ≠ l) (hkl' : k' ≠ l') :
    ∃ i : Fin 2, S ≤ |center a T S S' σ k k' t i - center a T S S' τ l l' t i| := by
  by_cases h1 : 3 * (t - a) / T ≤ 1
  · refine ⟨0, ?_⟩
    rw [center_first_slot k k' h1, center_first_slot l l' h1]
    exact scaled_nat_gap hS hkl
  · by_cases h2 : 3 * (t - a) / T ≤ 2
    · refine ⟨1, ?_⟩
      rw [center_second_slot k k' (by linarith) h2,
        center_second_slot l l' (by linarith) h2]
      have hrow : privateRow S k - privateRow S l = -(S * k - S * l) := by
        dsimp [privateRow]
        ring
      rw [hrow, abs_neg]
      exact scaled_nat_gap hS hkl
    · refine ⟨0, ?_⟩
      rw [center_third_slot k k' (by linarith), center_third_slot l l' (by linarith)]
      exact hSS.trans (scaled_nat_gap (hS.trans hSS) hkl')

theorem negative_height {S S' : ℝ} (hS : 0 ≤ S) (hSS : S ≤ S')
    (a T t : ℝ) (k l : ℕ) : center a T S S' (-1) k l t 1 ≤ -S := by
  have hrow : privateRow S k ≤ -S := by
    dsimp [privateRow]
    nlinarith [show (0 : ℝ) ≤ k from Nat.cast_nonneg k]
  have hθ (j : ℕ) : 0 ≤ theta a T j t ∧ theta a T j t ≤ 1 :=
    ⟨ramp_nonneg _, ramp_le_one _⟩
  by_cases h1 : 3 * (t - a) / T ≤ 1
  · have h2 : theta a T 2 t = 0 := ramp_zero (by norm_num only [Nat.cast_ofNat, Nat.cast_zero] <;> linarith)
    simp [center, h2]
    have := mul_le_mul_of_nonneg_left hrow (hθ 0).1
    nlinarith
  · by_cases h2 : 3 * (t - a) / T ≤ 2
    · rw [center_second_slot k l (by linarith) h2]
      exact hrow
    · have h0 : theta a T 0 t = 1 := ramp_one (by norm_num only [Nat.cast_ofNat, Nat.cast_zero] <;> linarith)
      simp [center, h0]
      have hw : 0 ≤ 1 - theta a T 2 t := by linarith [(hθ 2).2]
      have hp := mul_le_mul_of_nonneg_left hrow hw
      have hq := mul_le_mul_of_nonneg_left hSS (hθ 2).1
      nlinarith

theorem center_start (a T S S' σ : ℝ) (k l : ℕ) :
    center a T S S' σ k l a = ![S * k, -S] :=
  center_source_collar k l (by simp)

theorem center_end {T : ℝ} (hT : 0 < T) (a S S' σ : ℝ) (k l : ℕ) :
    center a T S S' σ k l (a + T) = ![S' * l, σ * S'] := by
  apply center_target_collar
  have hT0 : T ≠ 0 := ne_of_gt hT
  field_simp
  linarith

end VelocityDetection.CenterPaths
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_UniformDerivatives
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection.UniformDerivatives
open scoped BigOperators Topology ContDiff
open Set Function Filter
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ContDiff
open scoped Topology ContDiff BigOperators
variable {I E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem Bounded.upTo {f : I → E → F} (hf : Bounded f) (n : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ i ≤ n, ∀ a x, ‖iteratedFDeriv ℝ i (f a) x‖ ≤ C := by
  induction n with
  | zero =>
    obtain ⟨C, _, hC⟩ := hf 0
    exact ⟨max 1 C, le_max_left _ _, fun i hi a x =>
      (by
        have : i = 0 := by omega
        subst i
        exact (hC a x).trans (le_max_right _ _))⟩
  | succ n ih =>
    obtain ⟨C, hC, hc⟩ := ih
    obtain ⟨D, _, hd⟩ := hf (n + 1)
    refine ⟨max C D, hC.trans (le_max_left _ _), ?_⟩
    intro i hi a x
    by_cases h : i ≤ n
    · exact (hc i h a x).trans (le_max_left _ _)
    · have : i = n + 1 := by omega
      subst i
      exact (hd a x).trans (le_max_right _ _)

theorem Positive.upTo {f : I → E → F} (hf : Positive f) (n : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ i, 1 ≤ i → i ≤ n → ∀ a x,
      ‖iteratedFDeriv ℝ i (f a) x‖ ≤ C := by
  induction n with
  | zero => exact ⟨1, le_rfl, fun i hi hn => by omega⟩
  | succ n ih =>
    obtain ⟨C, hC, hc⟩ := ih
    obtain ⟨D, _, hd⟩ := hf (n + 1) (by omega)
    refine ⟨max C D, hC.trans (le_max_left _ _), ?_⟩
    intro i hi hn a x
    by_cases h : i ≤ n
    · exact (hc i hi h a x).trans (le_max_left _ _)
    · have : i = n + 1 := by omega
      subst i
      exact (hd a x).trans (le_max_right _ _)

theorem Bounded.comp {g : I → F → G} {f : I → E → F}
    (hg : ∀ a, ContDiff ℝ ∞ (g a)) (hf : ∀ a, ContDiff ℝ ∞ (f a))
    (hgb : Bounded g) (hfb : Positive f) : Bounded (fun a x => g a (f a x)) := by
  intro n
  obtain ⟨C, hC, hc⟩ := hgb.upTo n
  obtain ⟨D, hD, hd⟩ := hfb.upTo n
  refine ⟨n.factorial * C * D ^ n, by positivity, ?_⟩
  intro a x
  exact norm_iteratedFDeriv_comp_le (hg a) (hf a) (by exact_mod_cast le_top) x
    (fun i hi => hc i hi a (f a x))
    (fun i hi hn => (hd i hi hn a x).trans (by simpa using pow_le_pow_right₀ hD hi))

theorem Bounded.add {f g : I → E → F} (hf : ∀ a, ContDiff ℝ ∞ (f a))
    (hg : ∀ a, ContDiff ℝ ∞ (g a)) (hfb : Bounded f) (hgb : Bounded g) :
    Bounded (fun a x => f a x + g a x) := by
  intro n
  obtain ⟨C, hC, hc⟩ := hfb n
  obtain ⟨D, hD, hd⟩ := hgb n
  refine ⟨C + D, by positivity, fun a x => ?_⟩
  rw [fun_iteratedFDeriv_add_apply ((hf a).of_le (show (n : ℕ∞ω) ≤ ∞ by exact_mod_cast le_top)).contDiffAt
    ((hg a).of_le (show (n : ℕ∞ω) ≤ ∞ by exact_mod_cast le_top)).contDiffAt]
  exact (norm_add_le _ _).trans (add_le_add (hc a x) (hd a x))

theorem Bounded.sub {f g : I → E → F} (hf : ∀ a, ContDiff ℝ ∞ (f a))
    (hg : ∀ a, ContDiff ℝ ∞ (g a)) (hfb : Bounded f) (hgb : Bounded g) :
    Bounded (fun a x => f a x - g a x) := by
  intro n
  obtain ⟨C, hC, hc⟩ := hfb n
  obtain ⟨D, hD, hd⟩ := hgb n
  refine ⟨C + D, by positivity, fun a x => ?_⟩
  rw [fun_iteratedFDeriv_sub_apply ((hf a).of_le (show (n : ℕ∞ω) ≤ ∞ by exact_mod_cast le_top)).contDiffAt
    ((hg a).of_le (show (n : ℕ∞ω) ≤ ∞ by exact_mod_cast le_top)).contDiffAt]
  exact (norm_sub_le _ _).trans (add_le_add (hc a x) (hd a x))

theorem Bounded.mul {f g : I → E → ℝ} (hf : ∀ a, ContDiff ℝ ∞ (f a))
    (hg : ∀ a, ContDiff ℝ ∞ (g a)) (hfb : Bounded f) (hgb : Bounded g) :
    Bounded (fun a x => f a x * g a x) := by
  intro n
  obtain ⟨C, hC, hc⟩ := hfb.upTo n
  obtain ⟨D, hD, hd⟩ := hgb.upTo n
  refine ⟨∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * C * D, by positivity, ?_⟩
  intro a x
  apply (norm_iteratedFDeriv_mul_le (hf a) (hg a) x (show (n : ℕ∞ω) ≤ ∞ by exact_mod_cast le_top)).trans
  apply Finset.sum_le_sum
  intro i hi
  have hin : i ≤ n := by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hi
  gcongr
  · exact hc i hin a x
  · exact hd (n - i) (Nat.sub_le _ _) a x

theorem norm_precomp_le (L : E →L[ℝ] F) (hL : ‖L‖ ≤ 1) {f : F → G}
    (hf : ContDiff ℝ ∞ f) (n : ℕ) (x : E) :
    ‖iteratedFDeriv ℝ n (f ∘ L) x‖ ≤ ‖iteratedFDeriv ℝ n f (L x)‖ := by
  rw [L.iteratedFDeriv_comp_right hf x (by exact_mod_cast le_top)]
  apply (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
  apply mul_le_of_le_one_right (norm_nonneg _)
  exact Finset.prod_le_one (fun _ _ => norm_nonneg _) (fun _ _ => hL)

theorem Bounded.precomp {f : I → F → G} (hf : ∀ a, ContDiff ℝ ∞ (f a))
    (hfb : Bounded f) (L : E →L[ℝ] F) (hL : ‖L‖ ≤ 1) :
    Bounded (fun a x => f a (L x)) := by
  intro n
  obtain ⟨C, hC, hc⟩ := hfb n
  exact ⟨C, hC, fun a x => (norm_precomp_le L hL (hf a) n x).trans (hc a (L x))⟩

theorem Positive.precomp {f : I → F → G} (hf : ∀ a, ContDiff ℝ ∞ (f a))
    (hfb : Positive f) (L : E →L[ℝ] F) (hL : ‖L‖ ≤ 1) :
    Positive (fun a x => f a (L x)) := by
  intro n hn
  obtain ⟨C, hC, hc⟩ := hfb n hn
  exact ⟨C, hC, fun a x => (norm_precomp_le L hL (hf a) n x).trans (hc a (L x))⟩

theorem Positive.linear (L : E →L[ℝ] F) : Positive (fun _ : I => L) := by
  intro n hn
  refine ⟨‖L‖, norm_nonneg _, fun _ x => ?_⟩
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  change ‖iteratedFDeriv ℝ (n + 1) (L : E → F) x‖ ≤ ‖L‖
  rw [← norm_iteratedFDeriv_fderiv]
  have hd : fderiv ℝ (L : E → F) = fun _ => L := funext fun _ => L.fderiv
  rw [hd]
  cases n with
  | zero => simp
  | succ n => simp [iteratedFDeriv_succ_const]

theorem Positive.sub {f g : I → E → F} (hf : ∀ a, ContDiff ℝ ∞ (f a))
    (hg : ∀ a, ContDiff ℝ ∞ (g a)) (hfb : Positive f) (hgb : Positive g) :
    Positive (fun a x => f a x - g a x) := by
  intro n hn
  obtain ⟨C, hC, hc⟩ := hfb n hn
  obtain ⟨D, hD, hd⟩ := hgb n hn
  refine ⟨C + D, by positivity, fun a x => ?_⟩
  rw [fun_iteratedFDeriv_sub_apply (contDiff_infty.mp (hf a) n).contDiffAt
    (contDiff_infty.mp (hg a) n).contDiffAt]
  exact (norm_sub_le _ _).trans (add_le_add (hc a x) (hd a x))

theorem Positive.div {f : I → E → ℝ} (hf : ∀ a, ContDiff ℝ ∞ (f a))
    (hfb : Positive f) (R : I → ℝ) (hR : ∀ a, 1 ≤ R a) :
    Positive (fun a x => f a x / R a) := by
  intro n hn
  obtain ⟨C, hC, hc⟩ := hfb n hn
  refine ⟨C, hC, fun a x => ?_⟩
  have hRa : 0 < R a := lt_of_lt_of_le zero_lt_one (hR a)
  have heq : (fun x => f a x / R a) = fun x => (R a)⁻¹ • f a x := by
    ext x; simp [div_eq_mul_inv, mul_comm]
  change ‖iteratedFDeriv ℝ n (fun x => f a x / R a) x‖ ≤ C
  rw [heq, iteratedFDeriv_const_smul_apply' (contDiff_infty.mp (hf a) n).contDiffAt, norm_smul]
  apply (mul_le_mul_of_nonneg_left (hc a x) (norm_nonneg _)).trans
  exact mul_le_of_le_one_left hC (by
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hRa)]
    exact inv_le_one_of_one_le₀ (hR a))

theorem Positive.deriv {f : I → ℝ → F} (hfb : Positive f) :
    Bounded (fun a => deriv (f a)) := by
  intro n
  obtain ⟨C, hC, hc⟩ := hfb (n + 1) (by omega)
  refine ⟨C, hC, fun a x => ?_⟩
  simpa only [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_succ'] using hc a x

end VelocityDetection.UniformDerivatives
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_CenterPathsSignedCenter
attribute [-instance] _root_.OAI.VelocityDetection.TailSpace.Jets.instCompleteSpaceSubtypeDataMemSubmoduleRealCompatibleJets _root_.OAI.VelocityDetection.TailSpace.Jets.instNormedAddCommGroupSubtypeDataMemSubmoduleRealCompatibleJets _root_.OAI.VelocityDetection.TailSpace.Jets.instNormedSpaceRealSubtypeDataMemSubmoduleCompatibleJets _root_.OAI.VelocityDetection.TailSpace.instCompleteSpaceSubtypeProdZeroAtInftyContinuousMapCoordRealAEEqFunVolumeMemAddSubgroupLpOfNatENNRealSubmoduleCompatible
attribute [-simp] _root_.OAI.VelocityDetection.Cylinder.join_split _root_.OAI.VelocityDetection.Effective.Recipe.eval_center _root_.OAI.VelocityDetection.Effective.Recipe.eval_theta _root_.OAI.VelocityDetection.HeatKernels.integral_kernel _root_.OAI.VelocityDetection.HeatKernels.integral_normal _root_.OAI.VelocityDetection.HeatKernels.normal_two_neg _root_.OAI.VelocityDetection.JointCalculus.horizontalLinear_apply _root_.OAI.VelocityDetection.JointCalculus.projection_apply _root_.OAI.VelocityDetection.MildScalar.SupportedData.curve_apply _root_.OAI.VelocityDetection.MildScalar.SupportedData.jets_value _root_.OAI.VelocityDetection.MildScalar.driftKernel_apply _root_.OAI.VelocityDetection.MildScalar.extend_lowerCurve _root_.OAI.VelocityDetection.MildScalar.lowerCurve_apply _root_.OAI.VelocityDetection.MildScalar.shortCurve_apply _root_.OAI.VelocityDetection.MildScalar.valueTailL_apply _root_.OAI.VelocityDetection.Observation.horizontal_join _root_.OAI.VelocityDetection.PeriodicMild.PeriodicData.jets_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.averageL_apply _root_.OAI.VelocityDetection.PeriodicSpace.Jets.average_zero_scale _root_.OAI.VelocityDetection.PeriodicSpace.Jets.differentiate_average _root_.OAI.VelocityDetection.PeriodicSpace.Jets.differentiate_translate _root_.OAI.VelocityDetection.PeriodicSpace.Jets.evaluate_apply _root_.OAI.VelocityDetection.PeriodicSpace.Jets.glue_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_smul _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_zero _root_.OAI.VelocityDetection.PeriodicSpace.Jets.norm_translate _root_.OAI.VelocityDetection.PeriodicSpace.Jets.restrict_ofPeriodicCurve _root_.OAI.VelocityDetection.PeriodicSpace.Jets.restrict_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_entry _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_zero _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofPeriodicCurve _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofSmoothPeriodic _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofValue _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_product _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_smul _root_.OAI.VelocityDetection.PeriodicSpace.Jets.wordPartial_cons _root_.OAI.VelocityDetection.PeriodicSpace.Jets.wordPartial_nil _root_.OAI.VelocityDetection.PeriodicSpace.cover_add _root_.OAI.VelocityDetection.PeriodicSpace.cover_sub _root_.OAI.VelocityDetection.PeriodicSpace.cover_zero _root_.OAI.VelocityDetection.PeriodicSpace.mul_apply _root_.OAI.VelocityDetection.PeriodicSpace.norm_realLift _root_.OAI.VelocityDetection.PeriodicSpace.norm_translate _root_.OAI.VelocityDetection.PeriodicSpace.realLift_add _root_.OAI.VelocityDetection.PeriodicSpace.realLift_apply _root_.OAI.VelocityDetection.PeriodicSpace.realLift_neg _root_.OAI.VelocityDetection.PeriodicSpace.realLift_ofPeriodic _root_.OAI.VelocityDetection.PeriodicSpace.realLift_smul _root_.OAI.VelocityDetection.PeriodicSpace.realLift_sub _root_.OAI.VelocityDetection.PeriodicSpace.realLift_zero _root_.OAI.VelocityDetection.PeriodicSpace.translate_add _root_.OAI.VelocityDetection.PeriodicSpace.translate_apply _root_.OAI.VelocityDetection.PeriodicSpace.translate_zero _root_.OAI.VelocityDetection.Periodization.lattice_add _root_.OAI.VelocityDetection.Periodization.lattice_zero _root_.OAI.VelocityDetection.RoutingArray.driftData_scalar _root_.OAI.VelocityDetection.SmoothProfiles.impulseData_scalar _root_.OAI.VelocityDetection.TailSpace.Jets.averageL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.average_zero_scale _root_.OAI.VelocityDetection.TailSpace.Jets.differentiateL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_average _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_entry _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_heat _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_translate _root_.OAI.VelocityDetection.TailSpace.Jets.entry_ofSmoothCompact _root_.OAI.VelocityDetection.TailSpace.Jets.evaluate_apply _root_.OAI.VelocityDetection.TailSpace.Jets.glue_value _root_.OAI.VelocityDetection.TailSpace.Jets.gradient_add _root_.OAI.VelocityDetection.TailSpace.Jets.gradient_smul _root_.OAI.VelocityDetection.TailSpace.Jets.gradient_zero _root_.OAI.VelocityDetection.TailSpace.Jets.heatExtension_of_nonneg _root_.OAI.VelocityDetection.TailSpace.Jets.heat_zero _root_.OAI.VelocityDetection.TailSpace.Jets.laplaceL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.laplace_heat _root_.OAI.VelocityDetection.TailSpace.Jets.norm_translate _root_.OAI.VelocityDetection.TailSpace.Jets.productL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.restrictL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_entry _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_product _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_restrict _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_value _root_.OAI.VelocityDetection.TailSpace.Jets.translate_add _root_.OAI.VelocityDetection.TailSpace.Jets.translate_entry _root_.OAI.VelocityDetection.TailSpace.Jets.translate_value _root_.OAI.VelocityDetection.TailSpace.Jets.translate_zero _root_.OAI.VelocityDetection.TailSpace.Jets.value_add _root_.OAI.VelocityDetection.TailSpace.Jets.value_ofSmoothCompact _root_.OAI.VelocityDetection.TailSpace.Jets.value_ofSupportedCurve _root_.OAI.VelocityDetection.TailSpace.Jets.value_ofValue _root_.OAI.VelocityDetection.TailSpace.Jets.value_product _root_.OAI.VelocityDetection.TailSpace.Jets.value_smul _root_.OAI.VelocityDetection.TailSpace.Jets.wordPartial_cons _root_.OAI.VelocityDetection.TailSpace.Jets.wordPartial_nil _root_.OAI.VelocityDetection.TailSpace.eval_apply _root_.OAI.VelocityDetection.TailSpace.mul_apply _root_.OAI.VelocityDetection.TailSpace.norm_translate _root_.OAI.VelocityDetection.TailSpace.ofCompact_apply _root_.OAI.VelocityDetection.TailSpace.toC0_apply _root_.OAI.VelocityDetection.TailSpace.toL1_apply _root_.OAI.VelocityDetection.TailSpace.translate_add _root_.OAI.VelocityDetection.TailSpace.translate_apply _root_.OAI.VelocityDetection.TailSpace.translate_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection.CenterPaths
open scoped BigOperators Topology ContDiff
open Set Function Filter
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ContDiff
open scoped Topology ContDiff BigOperators

theorem signed_source_negative (a T S S' σ₁ : ℝ) (k l : ℕ) :
    signedCenter a T S S' (-1) σ₁ k l = center a T S S' σ₁ k l := by
  ext t i
  fin_cases i <;> simp [signedCenter]

theorem signed_start (a T S S' σ₀ σ₁ : ℝ) (k l : ℕ) :
    signedCenter a T S S' σ₀ σ₁ k l a = ![S * k, σ₀ * S] := by
  rw [signedCenter, center_start]
  have ht : theta a T 0 a = 0 := by
    simp only [theta, sub_self, mul_zero, zero_div, Nat.cast_zero]
    exact ramp_zero (by norm_num)
  rw [ht]
  ext i
  fin_cases i <;> simp
  ring

theorem signed_end {T : ℝ} (hT : 0 < T) (a S S' σ₀ σ₁ : ℝ) (k l : ℕ) :
    signedCenter a T S S' σ₀ σ₁ k l (a + T) = ![S' * l, σ₁ * S'] := by
  rw [signedCenter, center_end hT]
  have ht : theta a T 0 (a + T) = 1 := by
    simp only [theta, add_sub_cancel_left, Nat.cast_zero, sub_zero]
    rw [mul_div_cancel_right₀ _ hT.ne']
    exact ramp_one (by norm_num)
  rw [ht]
  ext i
  fin_cases i <;> simp

end VelocityDetection.CenterPaths
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_PulseBounds
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection.SmoothProfiles
open scoped BigOperators Topology ContDiff
open Set Function Filter
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ContDiff
open scoped Topology ContDiff BigOperators

theorem compactSupport_iteratedPulse (m : ℕ) : HasCompactSupport (iteratedDeriv m pulse) := by
  induction m with
  | zero => simpa only [iteratedDeriv_zero] using compactSupport_pulse
  | succ m ih => simpa only [iteratedDeriv_succ] using ih.deriv

theorem positive_derivatives_bounded (m : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t, |iteratedDeriv (m + 1) step t| ≤ B := by
  obtain ⟨B, hB⟩ := (compactSupport_iteratedPulse m).exists_bound_of_continuous
    ((contDiff_infty.mp contDiff_pulse m).continuous_iteratedDeriv' m)
  refine ⟨max B 0, le_max_right _ _, fun t => ?_⟩
  simpa only [iteratedDeriv_succ', pulse, Real.norm_eq_abs] using (hB t).trans (le_max_left B 0)

theorem iteratedDeriv_affine {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (A B : ℝ) (m : ℕ) :
    iteratedDeriv m (fun t => f (A * t + B)) =
      fun t => A ^ m * iteratedDeriv m f (A * t + B) := by
  have hf' : ContDiff ℝ m (fun t => f (t + B)) :=
    (contDiff_infty.mp hf m).comp (by fun_prop)
  simpa only [iteratedDeriv_comp_add_const] using
    (iteratedDeriv_comp_const_mul hf' A)

end VelocityDetection.SmoothProfiles
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_PathBounds
attribute [-simp] _root_.OAI.VelocityDetection.Effective.Recipe.eval_center _root_.OAI.VelocityDetection.Effective.Recipe.eval_step _root_.OAI.VelocityDetection.Effective.Recipe.eval_theta
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection.CenterPaths
open scoped BigOperators Topology ContDiff
open Set Function Filter
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ContDiff
open scoped Topology ContDiff BigOperators
open SmoothProfiles

theorem iteratedDeriv_theta (a T : ℝ) (j m : ℕ) (t : ℝ) :
    iteratedDeriv m (theta a T j) t = (6 / T) ^ m *
      iteratedDeriv m step (2 * (3 * (t - a) / T - j) - 1 / 2) := by
  have heq : theta a T j = fun t => step ((6 / T) * t + (-6 * a / T - 2 * j - 1 / 2)) := by
    funext t
    dsimp [theta, ramp]
    congr 1
    ring
  rw [heq, iteratedDeriv_affine Real.smoothTransition.contDiff]
  have heqarg : (6 / T) * t + (-6 * a / T - 2 * j - 1 / 2) =
      2 * (3 * (t - a) / T - j) - 1 / 2 := by ring
  dsimp only
  rw [heqarg]

theorem center_horizontal_affine (a T S S' σ : ℝ) (k l : ℕ) (t : ℝ) :
    center a T S S' σ k l t 0 = S * k + (S' * l - S * k) * theta a T 1 t := by
  simp only [center, Matrix.cons_val_zero]
  ring

theorem center_vertical_affine (a T S S' σ : ℝ) (k l : ℕ) (t : ℝ) :
    center a T S S' σ k l t 1 = -S +
      ((privateRow S k + S) * theta a T 0 t + (σ * S' - privateRow S k) * theta a T 2 t) := by
  simp [center]
  ring

theorem iteratedDeriv_center_horizontal (a T S S' σ : ℝ) (k l m : ℕ) (t : ℝ) :
    iteratedDeriv (m + 1) (fun s => center a T S S' σ k l s 0) t =
      (S' * l - S * k) * iteratedDeriv (m + 1) (theta a T 1) t := by
  have heq : (fun s => center a T S S' σ k l s 0) =
      fun s => S * k + (S' * l - S * k) * theta a T 1 s :=
    funext (center_horizontal_affine a T S S' σ k l)
  rw [heq, iteratedDeriv_const_add (by omega), iteratedDeriv_const_mul_field]

theorem iteratedDeriv_center_vertical (a T S S' σ : ℝ) (k l m : ℕ) (t : ℝ) :
    iteratedDeriv (m + 1) (fun s => center a T S S' σ k l s 1) t =
      (privateRow S k + S) * iteratedDeriv (m + 1) (theta a T 0) t +
      (σ * S' - privateRow S k) * iteratedDeriv (m + 1) (theta a T 2) t := by
  have heq : (fun s => center a T S S' σ k l s 1) =
      fun s => -S + ((privateRow S k + S) * theta a T 0 s +
        (σ * S' - privateRow S k) * theta a T 2 s) :=
    funext (center_vertical_affine a T S S' σ k l)
  rw [heq, iteratedDeriv_const_add (by omega)]
  have h₀ : ContDiff ℝ (m + 1 : ℕ) (fun s => (privateRow S k + S) * theta a T 0 s) :=
    (contDiff_infty.mp (by fun_prop : ContDiff ℝ ∞ _) (m + 1))
  have h₂ : ContDiff ℝ (m + 1 : ℕ) (fun s => (σ * S' - privateRow S k) * theta a T 2 s) :=
    (contDiff_infty.mp (by fun_prop : ContDiff ℝ ∞ _) (m + 1))
  rw [iteratedDeriv_fun_add h₀.contDiffAt h₂.contDiffAt,
    iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field]

theorem theta_derivative_bound (m : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (a T : ℝ) (_ : 0 < T) (j : ℕ) (t : ℝ),
      |iteratedDeriv (m + 1) (theta a T j) t| ≤ B / T ^ (m + 1) := by
  obtain ⟨B, hB, hBound⟩ := positive_derivatives_bounded m
  refine ⟨6 ^ (m + 1) * B, by positivity, fun a T hT j t => ?_⟩
  rw [iteratedDeriv_theta, abs_mul, abs_pow, abs_of_pos (by positivity : 0 < 6 / T)]
  calc
    _ ≤ (6 / T) ^ (m + 1) * B :=
      mul_le_mul_of_nonneg_left (hBound _) (by positivity)
    _ = _ := by rw [div_pow]; ring

theorem center_derivative_bound (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a T S S' σ : ℝ) (k l : ℕ), 0 < T →
      |S| ≤ T → |S * k| ≤ T → |S' * l| ≤ T → |privateRow S k| ≤ T → |σ * S'| ≤ T →
      ∀ (t : ℝ) (i : Fin 2),
        |iteratedDeriv (m + 1) (fun s => center a T S S' σ k l s i) t| ≤ C / T ^ m := by
  obtain ⟨B, hB, hBound⟩ := theta_derivative_bound m
  refine ⟨4 * B, by positivity, ?_⟩
  intro a T S S' σ k l hT hS hSk hSl hY hσ t i
  have hnum : 0 ≤ B / T ^ (m + 1) := by positivity
  have hcoef₀ : |S' * l - S * k| ≤ 2 * T := by
    calc
      _ ≤ |S' * l| + |S * k| := abs_sub _ _
      _ ≤ _ := by linarith
  have hcoef₁ : |privateRow S k + S| ≤ 2 * T := by
    calc
      _ ≤ |privateRow S k| + |S| := abs_add_le _ _
      _ ≤ _ := by linarith
  have hcoef₂ : |σ * S' - privateRow S k| ≤ 2 * T := by
    calc
      _ ≤ |σ * S'| + |privateRow S k| := abs_sub _ _
      _ ≤ _ := by linarith
  have hscale : 4 * T * (B / T ^ (m + 1)) = 4 * B / T ^ m := by
    rw [pow_succ]
    field_simp
  fin_cases i
  · change |iteratedDeriv (m + 1) (fun s => center a T S S' σ k l s 0) t| ≤ _
    rw [iteratedDeriv_center_horizontal, abs_mul]
    calc
      _ ≤ (2 * T) * (B / T ^ (m + 1)) :=
        mul_le_mul hcoef₀ (hBound a T hT 1 t) (abs_nonneg _) (by positivity)
      _ ≤ 4 * T * (B / T ^ (m + 1)) := by nlinarith
      _ = _ := hscale
  · change |iteratedDeriv (m + 1) (fun s => center a T S S' σ k l s 1) t| ≤ _
    rw [iteratedDeriv_center_vertical]
    calc
      _ ≤ |(privateRow S k + S) * iteratedDeriv (m + 1) (theta a T 0) t| +
          |(σ * S' - privateRow S k) * iteratedDeriv (m + 1) (theta a T 2) t| := abs_add_le _ _
      _ ≤ (2 * T) * (B / T ^ (m + 1)) + (2 * T) * (B / T ^ (m + 1)) := by
        simp only [abs_mul]
        exact add_le_add
          (mul_le_mul hcoef₁ (hBound a T hT 0 t) (abs_nonneg _) (by positivity))
          (mul_le_mul hcoef₂ (hBound a T hT 2 t) (abs_nonneg _) (by positivity))
      _ = _ := by linarith [hscale]

end VelocityDetection.CenterPaths
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_SpatialSlices
attribute [-instance] _root_.OAI.VelocityDetection.TailSpace.Jets.instCompleteSpaceSubtypeDataMemSubmoduleRealCompatibleJets _root_.OAI.VelocityDetection.TailSpace.Jets.instNormedAddCommGroupSubtypeDataMemSubmoduleRealCompatibleJets _root_.OAI.VelocityDetection.TailSpace.Jets.instNormedSpaceRealSubtypeDataMemSubmoduleCompatibleJets _root_.OAI.VelocityDetection.TailSpace.instCompleteSpaceSubtypeProdZeroAtInftyContinuousMapCoordRealAEEqFunVolumeMemAddSubgroupLpOfNatENNRealSubmoduleCompatible
attribute [-simp] _root_.OAI.VelocityDetection.Cylinder.join_split _root_.OAI.VelocityDetection.HeatKernels.integral_kernel _root_.OAI.VelocityDetection.HeatKernels.integral_normal _root_.OAI.VelocityDetection.HeatKernels.normal_two_neg _root_.OAI.VelocityDetection.JointCalculus.horizontalLinear_apply _root_.OAI.VelocityDetection.JointCalculus.projection_apply _root_.OAI.VelocityDetection.MildScalar.SupportedData.curve_apply _root_.OAI.VelocityDetection.MildScalar.SupportedData.jets_value _root_.OAI.VelocityDetection.MildScalar.driftKernel_apply _root_.OAI.VelocityDetection.MildScalar.extend_lowerCurve _root_.OAI.VelocityDetection.MildScalar.lowerCurve_apply _root_.OAI.VelocityDetection.MildScalar.shortCurve_apply _root_.OAI.VelocityDetection.MildScalar.valueTailL_apply _root_.OAI.VelocityDetection.Observation.horizontal_join _root_.OAI.VelocityDetection.PeriodicMild.PeriodicData.jets_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.averageL_apply _root_.OAI.VelocityDetection.PeriodicSpace.Jets.average_zero_scale _root_.OAI.VelocityDetection.PeriodicSpace.Jets.differentiate_average _root_.OAI.VelocityDetection.PeriodicSpace.Jets.differentiate_translate _root_.OAI.VelocityDetection.PeriodicSpace.Jets.evaluate_apply _root_.OAI.VelocityDetection.PeriodicSpace.Jets.glue_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_smul _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_zero _root_.OAI.VelocityDetection.PeriodicSpace.Jets.norm_translate _root_.OAI.VelocityDetection.PeriodicSpace.Jets.restrict_ofPeriodicCurve _root_.OAI.VelocityDetection.PeriodicSpace.Jets.restrict_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_entry _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_zero _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofPeriodicCurve _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofSmoothPeriodic _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofValue _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_product _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_smul _root_.OAI.VelocityDetection.PeriodicSpace.Jets.wordPartial_cons _root_.OAI.VelocityDetection.PeriodicSpace.Jets.wordPartial_nil _root_.OAI.VelocityDetection.PeriodicSpace.cover_add _root_.OAI.VelocityDetection.PeriodicSpace.cover_sub _root_.OAI.VelocityDetection.PeriodicSpace.cover_zero _root_.OAI.VelocityDetection.PeriodicSpace.mul_apply _root_.OAI.VelocityDetection.PeriodicSpace.norm_realLift _root_.OAI.VelocityDetection.PeriodicSpace.norm_translate _root_.OAI.VelocityDetection.PeriodicSpace.realLift_add _root_.OAI.VelocityDetection.PeriodicSpace.realLift_apply _root_.OAI.VelocityDetection.PeriodicSpace.realLift_neg _root_.OAI.VelocityDetection.PeriodicSpace.realLift_ofPeriodic _root_.OAI.VelocityDetection.PeriodicSpace.realLift_smul _root_.OAI.VelocityDetection.PeriodicSpace.realLift_sub _root_.OAI.VelocityDetection.PeriodicSpace.realLift_zero _root_.OAI.VelocityDetection.PeriodicSpace.translate_add _root_.OAI.VelocityDetection.PeriodicSpace.translate_apply _root_.OAI.VelocityDetection.PeriodicSpace.translate_zero _root_.OAI.VelocityDetection.Periodization.lattice_add _root_.OAI.VelocityDetection.Periodization.lattice_zero _root_.OAI.VelocityDetection.RoutingArray.driftData_scalar _root_.OAI.VelocityDetection.SmoothProfiles.impulseData_scalar _root_.OAI.VelocityDetection.TailSpace.Jets.averageL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.average_zero_scale _root_.OAI.VelocityDetection.TailSpace.Jets.differentiateL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_average _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_entry _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_heat _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_translate _root_.OAI.VelocityDetection.TailSpace.Jets.entry_ofSmoothCompact _root_.OAI.VelocityDetection.TailSpace.Jets.evaluate_apply _root_.OAI.VelocityDetection.TailSpace.Jets.glue_value _root_.OAI.VelocityDetection.TailSpace.Jets.gradient_add _root_.OAI.VelocityDetection.TailSpace.Jets.gradient_smul _root_.OAI.VelocityDetection.TailSpace.Jets.gradient_zero _root_.OAI.VelocityDetection.TailSpace.Jets.heatExtension_of_nonneg _root_.OAI.VelocityDetection.TailSpace.Jets.heat_zero _root_.OAI.VelocityDetection.TailSpace.Jets.laplaceL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.laplace_heat _root_.OAI.VelocityDetection.TailSpace.Jets.norm_translate _root_.OAI.VelocityDetection.TailSpace.Jets.productL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.restrictL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_entry _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_product _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_restrict _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_value _root_.OAI.VelocityDetection.TailSpace.Jets.translate_add _root_.OAI.VelocityDetection.TailSpace.Jets.translate_entry _root_.OAI.VelocityDetection.TailSpace.Jets.translate_value _root_.OAI.VelocityDetection.TailSpace.Jets.translate_zero _root_.OAI.VelocityDetection.TailSpace.Jets.value_add _root_.OAI.VelocityDetection.TailSpace.Jets.value_ofSmoothCompact _root_.OAI.VelocityDetection.TailSpace.Jets.value_ofSupportedCurve _root_.OAI.VelocityDetection.TailSpace.Jets.value_ofValue _root_.OAI.VelocityDetection.TailSpace.Jets.value_product _root_.OAI.VelocityDetection.TailSpace.Jets.value_smul _root_.OAI.VelocityDetection.TailSpace.Jets.wordPartial_cons _root_.OAI.VelocityDetection.TailSpace.Jets.wordPartial_nil _root_.OAI.VelocityDetection.TailSpace.eval_apply _root_.OAI.VelocityDetection.TailSpace.mul_apply _root_.OAI.VelocityDetection.TailSpace.norm_translate _root_.OAI.VelocityDetection.TailSpace.ofCompact_apply _root_.OAI.VelocityDetection.TailSpace.toC0_apply _root_.OAI.VelocityDetection.TailSpace.toL1_apply _root_.OAI.VelocityDetection.TailSpace.translate_add _root_.OAI.VelocityDetection.TailSpace.translate_apply _root_.OAI.VelocityDetection.TailSpace.translate_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection.SpatialCalculus
open scoped BigOperators Topology ContDiff
open Set Function Filter
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ContDiff
open scoped Topology ContDiff BigOperators

theorem contDiff_slice {n : ℕ} {v : VectorField n}
    (hv : ContDiff ℝ ∞ (fun q : ℝ × Coord n => v q.1 q.2)) (t : ℝ) :
    ContDiff ℝ ∞ (v t) :=
  hv.comp (show ContDiff ℝ ∞ (fun X : Coord n => (t, X)) from
    contDiff_const.prodMk contDiff_id)

theorem partialD_sum {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Coord n → ℝ)
    (hf : ∀ k ∈ s, Differentiable ℝ (f k)) (i : Fin n) (X : Coord n) :
    partialD i (fun Y => ∑ k ∈ s, f k Y) X = ∑ k ∈ s, partialD i (f k) X := by
  rw [partialD_eq_fderiv i (by fun_prop (disch := aesop)), fderiv_fun_sum]
  · simp only [sum_apply]
    exact Finset.sum_congr rfl (fun k hk => (partialD_eq_fderiv i (hf k hk) X).symm)
  · exact fun k hk => hf k hk X

theorem divergence_congr_at {n : ℕ} {u v : VectorField n} (t : ℝ) (X : Coord n)
    (heq : u t = v t) : divergence u t X = divergence v t X := by
  simp only [divergence, spatialD, heq]

theorem divergence_sum {ι : Type*} (s : Finset ι) (v : ι → VectorField 2)
    (hv : ∀ k ∈ s, ∀ t, ContDiff ℝ ∞ (v k t)) (t : ℝ) (X : Coord 2) :
    divergence (fun t X => ∑ k ∈ s, v k t X) t X = ∑ k ∈ s, divergence (v k) t X := by
  simp only [divergence]
  have h (i : Fin 2) : spatialD i (fun t X => (∑ k ∈ s, v k t X) i) t X =
      ∑ k ∈ s, spatialD i (fun t X => v k t X i) t X := by
    simp only [Finset.sum_apply]
    exact partialD_sum s (fun k X => v k t X i)
      (fun k hk => ((contDiff_apply ℝ ℝ i).comp (hv k hk t)).differentiable (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)) i X
  simp_rw [h]
  exact Finset.sum_comm

end VelocityDetection.SpatialCalculus
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_Expanding
attribute [-simp] _root_.OAI.VelocityDetection.Effective.ArrayRecipe.eval_duration _root_.OAI.VelocityDetection.Effective.ArrayRecipe.eval_initialCode _root_.OAI.VelocityDetection.Effective.ArrayRecipe.eval_radius _root_.OAI.VelocityDetection.Effective.ArrayRecipe.eval_spacing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection.Expanding
open scoped BigOperators Topology ContDiff
open Set Function Filter

private theorem lambda_pos {D : ℝ} (hD : 1 ≤ D) : 0 < lambda D := by
  dsimp [lambda]
  linarith

theorem initialRadius_pos {ν K D : ℝ} (hν : 0 < ν) (hK : 0 ≤ K) (hD : 1 ≤ D) :
    0 < initialRadius ν K D :=
  lt_of_lt_of_le (by positivity) (initialRadius_lower hν hK hD)

theorem duration_div_radius_sq {ν K D : ℝ} (hν : 0 < ν) (hK : 0 ≤ K)
    (hD : 1 ≤ D) (n : ℕ) :
    duration ν K D n / radius ν K D n ^ 2 =
      (16 * lambda D / initialRadius ν K D) *
        (K * D * (D / lambda D) ^ n + 2 * (lambda D)⁻¹ ^ n) := by
  have hr := ne_of_gt (initialRadius_pos hν hK hD)
  have hl := ne_of_gt (lambda_pos hD)
  unfold duration spacing radius count
  rw [pow_succ, pow_succ]
  simp only [div_pow, inv_pow]
  field_simp

private theorem coefficient_eq {ν K D : ℝ} (hν : 0 < ν) (hK : 0 ≤ K) (hD : 1 ≤ D) :
    (16 * lambda D / initialRadius ν K D) * (K * D + 2) =
      1 / (64 * 3000 * (1 + ν)) := by
  have hl := ne_of_gt (lambda_pos hD)
  have hν1 : 1 + ν ≠ 0 := by positivity
  have hkd : K * D + 2 ≠ 0 := by
    have : 0 ≤ K * D := mul_nonneg hK (by linarith)
    positivity
  unfold initialRadius
  field_simp
  ring

theorem loss_term_bound {ν K D : ℝ} (hν : 0 < ν) (hK : 0 ≤ K) (hD : 1 ≤ D) (n : ℕ) :
    0 ≤ duration ν K D n / radius ν K D n ^ 2 ∧
    duration ν K D n / radius ν K D n ^ 2 ≤
      (1 / (64 * 3000 * (1 + ν))) * (1 / 4 : ℝ) ^ n := by
  have hr := initialRadius_pos hν hK hD
  have hl := lambda_pos hD
  have hratio : D / lambda D = (1 / 4 : ℝ) := by
    dsimp [lambda]
    have : D ≠ 0 := by linarith
    field_simp
  have hinv : (lambda D)⁻¹ ≤ (1 / 4 : ℝ) := by
    simpa only [one_div] using
      one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 4) (lambda_ge_four hD)
  have hp : (lambda D)⁻¹ ^ n ≤ (1 / 4 : ℝ) ^ n :=
    pow_le_pow_left₀ (inv_nonneg.mpr hl.le) hinv n
  have hkd : 0 ≤ K * D := mul_nonneg hK (by linarith)
  rw [duration_div_radius_sq hν hK hD, hratio]
  constructor
  · positivity
  · calc
      (16 * lambda D / initialRadius ν K D) *
          (K * D * (1 / 4 : ℝ) ^ n + 2 * (lambda D)⁻¹ ^ n) ≤
          (16 * lambda D / initialRadius ν K D) *
            ((K * D + 2) * (1 / 4 : ℝ) ^ n) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        nlinarith
      _ = _ := by rw [← mul_assoc, coefficient_eq hν hK hD]

theorem summable_loss {ν K D : ℝ} (hν : 0 < ν) (hK : 0 ≤ K) (hD : 1 ≤ D) :
    Summable (fun n => duration ν K D n / radius ν K D n ^ 2) := by
  have hg : Summable (fun n : ℕ => (1 / 4 : ℝ) ^ n) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  exact Summable.of_nonneg_of_le (fun n => (loss_term_bound hν hK hD n).1)
    (fun n => (loss_term_bound hν hK hD n).2) (hg.mul_left _)

theorem stages_loss_lt {ν K D : ℝ} (hν : 0 < ν) (hK : 0 ≤ K) (hD : 1 ≤ D) :
    ν * 3000 * (∑' n : ℕ, duration ν K D n / radius ν K D n ^ 2) < (1 / 48 : ℝ) := by
  have hg : Summable (fun n : ℕ => (1 / 4 : ℝ) ^ n) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hs : (∑' n : ℕ, duration ν K D n / radius ν K D n ^ 2) ≤
      (1 / (64 * 3000 * (1 + ν))) * (4 / 3 : ℝ) := by
    calc
      _ ≤ ∑' n : ℕ, (1 / (64 * 3000 * (1 + ν))) * (1 / 4 : ℝ) ^ n :=
        Summable.tsum_le_tsum (fun n => (loss_term_bound hν hK hD n).2)
          (summable_loss hν hK hD) (hg.mul_left _)
      _ = _ := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num : 0 ≤ (1 / 4 : ℝ))
          (by norm_num : (1 / 4 : ℝ) < 1)]
        norm_num
  calc
    _ ≤ ν * 3000 * ((1 / (64 * 3000 * (1 + ν))) * (4 / 3 : ℝ)) :=
      mul_le_mul_of_nonneg_left hs (by positivity)
    _ = (ν / (1 + ν)) / 48 := by field_simp <;> ring
    _ < 1 / 48 := by
      apply div_lt_div_of_pos_right _ (by norm_num : (0 : ℝ) < 48)
      exact (div_lt_one (by positivity)).mpr (by linarith)

theorem loading_loss_lt {ν K D : ℝ} (hν : 0 < ν) (hK : 0 ≤ K) (hD : 1 ≤ D) :
    ν * 3000 / initialRadius ν K D ^ 2 < (1 / 48 : ℝ) := by
  have hr := initialRadius_pos hν hK hD
  have hlarge := initialRadius_lower hν hK hD
  have hνr : ν * 3000 < initialRadius ν K D := by linarith
  have h48 : (48 : ℝ) ≤ initialRadius ν K D := by linarith
  calc
    _ < initialRadius ν K D / initialRadius ν K D ^ 2 :=
      div_lt_div_of_pos_right hνr (sq_pos_of_pos hr)
    _ = 1 / initialRadius ν K D := by field_simp
    _ ≤ 1 / 48 := one_div_le_one_div_of_le (by norm_num) h48

theorem total_loss_lt {ν K D : ℝ} (hν : 0 < ν) (hK : 0 ≤ K) (hD : 1 ≤ D) :
    ν * 3000 * ((initialRadius ν K D)⁻¹ ^ 2 +
      ∑' n : ℕ, duration ν K D n / radius ν K D n ^ 2) < (1 / 24 : ℝ) := by
  have hload := loading_loss_lt hν hK hD
  have hstages := stages_loss_lt hν hK hD
  rw [mul_add]
  have heq : ν * 3000 * (initialRadius ν K D)⁻¹ ^ 2 =
      ν * 3000 / initialRadius ν K D ^ 2 := by rw [inv_pow, div_eq_mul_inv]
  rw [heq]
  linarith

theorem radius_next_ge {ν K D : ℝ} (hν : 0 < ν) (hK : 0 ≤ K) (hD : 1 ≤ D) (n : ℕ) :
    2 * radius ν K D n ≤ radius ν K D (n + 1) := by
  have hr : 0 ≤ radius ν K D n := (radius_ge_one hν hK hD n).trans' (by norm_num)
  have hl : 2 ≤ lambda D := by linarith [lambda_ge_four hD]
  calc
    _ ≤ lambda D * radius ν K D n := mul_le_mul_of_nonneg_right hl hr
    _ = _ := by simp only [radius, pow_succ] <;> ring

end VelocityDetection.Expanding
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_StageCounts
attribute [-simp] _root_.OAI.VelocityDetection.Effective.ArrayRecipe.eval_duration _root_.OAI.VelocityDetection.Effective.ArrayRecipe.eval_initialCode _root_.OAI.VelocityDetection.Effective.ArrayRecipe.eval_radius _root_.OAI.VelocityDetection.Effective.ArrayRecipe.eval_spacing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection.Expanding
open scoped BigOperators Topology ContDiff
open Set Function Filter
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ContDiff
open scoped Topology ContDiff BigOperators

theorem spacing_pos {ν K D : ℝ} (hν : 0 < ν) (hK : 0 ≤ K) (hD : 1 ≤ D) (n : ℕ) :
    0 < spacing ν K D n := by
  have := radius_ge_one hν hK hD n
  dsimp [spacing]
  linarith

theorem spacing_next_ge {ν K D : ℝ} (hν : 0 < ν) (hK : 0 ≤ K) (hD : 1 ≤ D) (n : ℕ) :
    spacing ν K D n ≤ spacing ν K D (n + 1) := by
  have := radius_next_ge hν hK hD n
  have := radius_ge_one hν hK hD n
  dsimp [spacing]
  linarith

theorem path_coordinate_bounds {ν K D : ℝ} (hν : 0 < ν) (hK : 0 ≤ K) (hD : 1 ≤ D)
    (n : ℕ) {k l : ℕ} (hk : (k : ℝ) ≤ count K D n)
    (hl : (l : ℝ) ≤ count K D (n + 1)) {σ : ℝ} (hσ : |σ| ≤ 1) :
    |spacing ν K D n| ≤ duration ν K D n ∧
    |spacing ν K D n * k| ≤ duration ν K D n ∧
    |spacing ν K D (n + 1) * l| ≤ duration ν K D n ∧
    |CenterPaths.privateRow (spacing ν K D n) k| ≤ duration ν K D n ∧
    |σ * spacing ν K D (n + 1)| ≤ duration ν K D n := by
  have hS := (spacing_pos hν hK hD n).le
  have hS' := (spacing_pos hν hK hD (n + 1)).le
  have hSS := spacing_next_ge hν hK hD n
  have hc := count_mono hK hD (Nat.le_succ n)
  have hC : 0 ≤ count K D (n + 1) := by dsimp [count] <;> positivity
  have hond : spacing ν K D (n + 1) ≤ duration ν K D n := by
    dsimp [duration]
    nlinarith
  have hy : |CenterPaths.privateRow (spacing ν K D n) k| ≤ duration ν K D n := by
    rw [CenterPaths.privateRow, abs_mul, abs_neg, abs_of_nonneg (by positivity), abs_of_nonneg hS]
    calc
      _ ≤ (count K D (n + 1) + 2) * spacing ν K D n :=
        mul_le_mul_of_nonneg_right (by linarith) hS
      _ ≤ (count K D (n + 1) + 2) * spacing ν K D (n + 1) :=
        mul_le_mul_of_nonneg_left hSS (by positivity)
      _ = _ := by dsimp [duration] <;> ring
  refine ⟨?_, ?_, ?_, hy, ?_⟩
  · rw [abs_of_nonneg hS]; exact hSS.trans hond
  · rw [abs_of_nonneg (mul_nonneg hS (Nat.cast_nonneg k))]
    have := mul_le_mul_of_nonneg_left (show (k : ℝ) ≤ count K D (n + 1) + 2 by linarith) hS'
    have := mul_le_mul_of_nonneg_right hSS (Nat.cast_nonneg k)
    dsimp [duration]
    linarith
  · rw [abs_of_nonneg (mul_nonneg hS' (Nat.cast_nonneg l))]
    have := mul_le_mul_of_nonneg_left hl hS'
    dsimp [duration]
    linarith
  · rw [abs_mul, abs_of_nonneg hS']
    exact (mul_le_mul_of_nonneg_right hσ hS').trans (by simpa using hond)

theorem startTime_strictMono {ν K D : ℝ} (hν : 0 < ν) (hK : 0 ≤ K) (hD : 1 ≤ D) :
    StrictMono (startTime ν K D) := by
  apply strictMono_nat_of_lt_succ
  intro n
  rw [startTime]
  linarith [duration_ge_one hν hK hD n]

end VelocityDetection.Expanding
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_StacksLookup
attribute [-instance] _root_.OAI.VelocityDetection.History.instFintypeActive
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection.Stacks
open scoped BigOperators Topology ContDiff
open Set Function Filter
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ContDiff
open scoped Topology ContDiff BigOperators
variable {N b : ℕ} (hb : 0 < b) (table : Fin N → Fin b → Option (Rule (Fin N) b))

theorem next_eq_of_lookup {c : Configuration (Fin N)} {r : Rule (Fin N) b}
    (h : lookup hb table c = some r) : next hb table c = applyRule r c := by
  simp only [next, h, Option.elim_some]

theorem next_eq_of_none {c : Configuration (Fin N)} (h : lookup hb table c = none) :
    next hb table c = c := by simp only [next, h, Option.elim_none]

end VelocityDetection.Stacks
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_ArrayTrajectories
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection.ExpandingArray
open scoped BigOperators Topology ContDiff
open Set Function Filter
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ContDiff
open scoped Topology ContDiff BigOperators
open Expanding Stacks

theorem time_in_stage {ν K D t : ℝ} (hν : 0 < ν) (hK : 0 ≤ K) (hD : 1 ≤ D) (ht : 1 ≤ t) :
    ∃ n, t ∈ Icc (startTime ν K D n) (startTime ν K D (n + 1)) := by
  have hex : ∃ n, t < startTime ν K D (n + 1) := by
    obtain ⟨n, hn⟩ := exists_nat_gt t
    refine ⟨n, ?_⟩
    have hs := startTime_ge hν hK hD (n + 1)
    simp only [Nat.cast_add, Nat.cast_one] at hs
    linarith
  let n := Nat.find hex
  refine ⟨n, ?_, (Nat.find_spec hex).le⟩
  cases hn : n with
  | zero => simpa only [hn, startTime] using ht
  | succ k =>
    have hk : ¬t < startTime ν K D (k + 1) := Nat.find_min hex (by omega : k < Nat.find hex)
    simpa only [hn] using not_lt.mp hk

end VelocityDetection.ExpandingArray
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_ClmDerivWithin
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open scoped BigOperators Topology ContDiff
open Set Function Filter
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ContDiff
open scoped Topology ContDiff BigOperators
open scoped Topology ContDiff ZeroAtInfty
open scoped Topology ContDiff ZeroAtInfty BigOperators
open scoped Topology

theorem clm_derivWithin {A B : Type*} [NormedAddCommGroup A]
    [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    (L : A →L[ℝ] B) {f : ℝ → A} {f' : A} {t : ℝ} {s : Set ℝ}
    (h : HasDerivWithinAt f f' s t) :
    HasDerivWithinAt (fun r => L (f r)) (L f') s t :=
  L.hasFDerivAt.comp_hasDerivWithinAt t h

end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_CompactIntegral
attribute [-instance] _root_.OAI.VelocityDetection.TailSpace.Jets.instCompleteSpaceSubtypeDataMemSubmoduleRealCompatibleJets _root_.OAI.VelocityDetection.TailSpace.Jets.instNormedAddCommGroupSubtypeDataMemSubmoduleRealCompatibleJets _root_.OAI.VelocityDetection.TailSpace.Jets.instNormedSpaceRealSubtypeDataMemSubmoduleCompatibleJets _root_.OAI.VelocityDetection.TailSpace.instCompleteSpaceSubtypeProdZeroAtInftyContinuousMapCoordRealAEEqFunVolumeMemAddSubgroupLpOfNatENNRealSubmoduleCompatible
attribute [-simp] _root_.OAI.VelocityDetection.Cylinder.join_split _root_.OAI.VelocityDetection.HeatKernels.integral_kernel _root_.OAI.VelocityDetection.HeatKernels.integral_normal _root_.OAI.VelocityDetection.HeatKernels.normal_two_neg _root_.OAI.VelocityDetection.JointCalculus.horizontalLinear_apply _root_.OAI.VelocityDetection.JointCalculus.projection_apply _root_.OAI.VelocityDetection.MildScalar.SupportedData.curve_apply _root_.OAI.VelocityDetection.MildScalar.SupportedData.jets_value _root_.OAI.VelocityDetection.MildScalar.driftKernel_apply _root_.OAI.VelocityDetection.MildScalar.extend_lowerCurve _root_.OAI.VelocityDetection.MildScalar.lowerCurve_apply _root_.OAI.VelocityDetection.MildScalar.shortCurve_apply _root_.OAI.VelocityDetection.MildScalar.valueTailL_apply _root_.OAI.VelocityDetection.Observation.horizontal_join _root_.OAI.VelocityDetection.PeriodicMild.PeriodicData.jets_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.averageL_apply _root_.OAI.VelocityDetection.PeriodicSpace.Jets.average_zero_scale _root_.OAI.VelocityDetection.PeriodicSpace.Jets.differentiate_average _root_.OAI.VelocityDetection.PeriodicSpace.Jets.differentiate_translate _root_.OAI.VelocityDetection.PeriodicSpace.Jets.evaluate_apply _root_.OAI.VelocityDetection.PeriodicSpace.Jets.glue_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_smul _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_zero _root_.OAI.VelocityDetection.PeriodicSpace.Jets.norm_translate _root_.OAI.VelocityDetection.PeriodicSpace.Jets.restrict_ofPeriodicCurve _root_.OAI.VelocityDetection.PeriodicSpace.Jets.restrict_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_entry _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_zero _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofPeriodicCurve _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofSmoothPeriodic _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofValue _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_product _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_smul _root_.OAI.VelocityDetection.PeriodicSpace.Jets.wordPartial_cons _root_.OAI.VelocityDetection.PeriodicSpace.Jets.wordPartial_nil _root_.OAI.VelocityDetection.PeriodicSpace.cover_add _root_.OAI.VelocityDetection.PeriodicSpace.cover_sub _root_.OAI.VelocityDetection.PeriodicSpace.cover_zero _root_.OAI.VelocityDetection.PeriodicSpace.mul_apply _root_.OAI.VelocityDetection.PeriodicSpace.norm_realLift _root_.OAI.VelocityDetection.PeriodicSpace.norm_translate _root_.OAI.VelocityDetection.PeriodicSpace.realLift_add _root_.OAI.VelocityDetection.PeriodicSpace.realLift_apply _root_.OAI.VelocityDetection.PeriodicSpace.realLift_neg _root_.OAI.VelocityDetection.PeriodicSpace.realLift_ofPeriodic _root_.OAI.VelocityDetection.PeriodicSpace.realLift_smul _root_.OAI.VelocityDetection.PeriodicSpace.realLift_sub _root_.OAI.VelocityDetection.PeriodicSpace.realLift_zero _root_.OAI.VelocityDetection.PeriodicSpace.translate_add _root_.OAI.VelocityDetection.PeriodicSpace.translate_apply _root_.OAI.VelocityDetection.PeriodicSpace.translate_zero _root_.OAI.VelocityDetection.Periodization.lattice_add _root_.OAI.VelocityDetection.Periodization.lattice_zero _root_.OAI.VelocityDetection.RoutingArray.driftData_scalar _root_.OAI.VelocityDetection.SmoothProfiles.impulseData_scalar _root_.OAI.VelocityDetection.TailSpace.Jets.averageL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.average_zero_scale _root_.OAI.VelocityDetection.TailSpace.Jets.differentiateL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_average _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_entry _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_heat _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_translate _root_.OAI.VelocityDetection.TailSpace.Jets.entry_ofSmoothCompact _root_.OAI.VelocityDetection.TailSpace.Jets.evaluate_apply _root_.OAI.VelocityDetection.TailSpace.Jets.glue_value _root_.OAI.VelocityDetection.TailSpace.Jets.gradient_add _root_.OAI.VelocityDetection.TailSpace.Jets.gradient_smul _root_.OAI.VelocityDetection.TailSpace.Jets.gradient_zero _root_.OAI.VelocityDetection.TailSpace.Jets.heatExtension_of_nonneg _root_.OAI.VelocityDetection.TailSpace.Jets.heat_zero _root_.OAI.VelocityDetection.TailSpace.Jets.laplaceL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.laplace_heat _root_.OAI.VelocityDetection.TailSpace.Jets.norm_translate _root_.OAI.VelocityDetection.TailSpace.Jets.productL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.restrictL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_entry _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_product _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_restrict _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_value _root_.OAI.VelocityDetection.TailSpace.Jets.translate_add _root_.OAI.VelocityDetection.TailSpace.Jets.translate_entry _root_.OAI.VelocityDetection.TailSpace.Jets.translate_value _root_.OAI.VelocityDetection.TailSpace.Jets.translate_zero _root_.OAI.VelocityDetection.TailSpace.Jets.value_add _root_.OAI.VelocityDetection.TailSpace.Jets.value_ofSmoothCompact _root_.OAI.VelocityDetection.TailSpace.Jets.value_ofSupportedCurve _root_.OAI.VelocityDetection.TailSpace.Jets.value_ofValue _root_.OAI.VelocityDetection.TailSpace.Jets.value_product _root_.OAI.VelocityDetection.TailSpace.Jets.value_smul _root_.OAI.VelocityDetection.TailSpace.Jets.wordPartial_cons _root_.OAI.VelocityDetection.TailSpace.Jets.wordPartial_nil _root_.OAI.VelocityDetection.TailSpace.eval_apply _root_.OAI.VelocityDetection.TailSpace.mul_apply _root_.OAI.VelocityDetection.TailSpace.norm_translate _root_.OAI.VelocityDetection.TailSpace.ofCompact_apply _root_.OAI.VelocityDetection.TailSpace.toC0_apply _root_.OAI.VelocityDetection.TailSpace.toL1_apply _root_.OAI.VelocityDetection.TailSpace.translate_add _root_.OAI.VelocityDetection.TailSpace.translate_apply _root_.OAI.VelocityDetection.TailSpace.translate_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection.CompactIntegral
open scoped BigOperators Topology ContDiff
open Set Function Filter
open MeasureTheory

theorem hasDerivAt_integral {n : ℕ} {F : ℝ × Coord n → ℝ}
    (hF : ContDiff ℝ 1 F) (t : ℝ) {K : Set (Coord n)} (hK : IsCompact K)
    (hoff : ∀ s ∈ Icc (t - 1) (t + 1), ∀ X ∉ K, F (s, X) = 0) :
    HasDerivAt (fun s => ∫ X, F (s, X))
      (∫ X, fderiv ℝ F (t, X) (1, 0)) t := by
  let F' : ℝ → Coord n → ℝ := fun s X => fderiv ℝ F (s, X) (1, 0)
  have hd (s : ℝ) (X : Coord n) : HasDerivAt (fun r => F (r, X)) (F' s X) s := by
    have hpair : HasDerivAt (fun r : ℝ => (r, X)) (1, 0) s :=
      (hasDerivAt_id s).prodMk (hasDerivAt_const s X)
    exact ((hF.differentiable (by norm_num) (s, X)).hasFDerivAt.comp_hasDerivAt s hpair)
  have hFc : Continuous F := hF.continuous
  have hF'c : Continuous (fun q : ℝ × Coord n => F' q.1 q.2) :=
    (hF.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hF'supp {s : ℝ} (hs : s ∈ Ioo (t - 1) (t + 1)) {X : Coord n} (hX : X ∉ K) :
      F' s X = 0 := by
    have he : (fun r => F (r, X)) =ᶠ[𝓝 s] (fun _ => (0 : ℝ)) := by
      filter_upwards [Icc_mem_nhds hs.1 hs.2] with r hr
      exact hoff r hr X hX
    exact (hd s X).unique ((hasDerivAt_const s 0).congr_of_eventuallyEq he)
  have hFcpt : HasCompactSupport (fun X => F (t, X)) := by
    apply HasCompactSupport.of_support_subset_isCompact hK
    intro X hX
    by_contra hnot
    exact hX (hoff t (by constructor <;> linarith) X hnot)
  have hFcX (s : ℝ) : Continuous (fun X => F (s, X)) :=
    hFc.comp (continuous_const.prodMk continuous_id)
  have hF'cX : Continuous (F' t) := hF'c.comp (continuous_const.prodMk continuous_id)
  obtain ⟨B, hB⟩ := ((isCompact_Icc (a := t - 1) (b := t + 1)).prod hK).exists_bound_of_continuousOn hF'c.continuousOn
  let bound : Coord n → ℝ := K.indicator (fun _ => B)
  have hboundint : Integrable bound := by
    exact (integrable_indicator_iff hK.measurableSet).2
      (integrableOn_const (C := B) (hK.measure_lt_top (μ := volume)).ne)
  have hb : ∀ X, ∀ s ∈ Ioo (t - 1) (t + 1), ‖F' s X‖ ≤ bound X := by
    intro X s hs
    by_cases hX : X ∈ K
    · simpa only [bound, indicator_of_mem hX] using hB (s, X) ⟨⟨hs.1.le, hs.2.le⟩, hX⟩
    · simp only [hF'supp hs hX, norm_zero, bound, indicator_of_notMem hX, le_refl]
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Ioo_mem_nhds (by linarith) (by linarith))
    (Filter.Eventually.of_forall (fun s => (hFcX s).aestronglyMeasurable))
    ((hFcX t).integrable_of_hasCompactSupport hFcpt) hF'cX.aestronglyMeasurable
    (Filter.Eventually.of_forall hb) hboundint
    (Filter.Eventually.of_forall (fun X s _ => hd s X))).2

theorem hasDerivAt_moving_capture {n : ℕ} {φ : Coord n → ℝ}
    {ρ : ℝ → Coord n → ℝ} {c : ℝ → Coord n}
    (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ)
    (hρ : ContDiff ℝ 1 (uncurry ρ)) (hc : ContDiff ℝ 1 c) (t : ℝ) :
    HasDerivAt (fun s => ∫ X, φ (X - c s) * ρ s X)
      (∫ X, φ (X - c t) * deriv (fun s => ρ s X) t -
        fderiv ℝ φ (X - c t) (deriv c t) * ρ t X) t := by
  let F : ℝ × Coord n → ℝ := fun q => φ (q.2 - c q.1) * ρ q.1 q.2
  have hF : ContDiff ℝ 1 F :=
    (hφ.comp (contDiff_snd.sub (hc.comp contDiff_fst))).mul hρ
  let K : Set (Coord n) := (fun q : ℝ × Coord n => c q.1 + q.2) ''
    (Icc (t - 1) (t + 1) ×ˢ tsupport φ)
  have hK : IsCompact K :=
    (isCompact_Icc.prod hφc).image ((hc.continuous.comp continuous_fst).add continuous_snd)
  have hoff : ∀ s ∈ Icc (t - 1) (t + 1), ∀ X ∉ K, F (s, X) = 0 := by
    intro s hs X hX
    have hz : φ (X - c s) = 0 := by
      by_contra hnz
      apply hX
      refine ⟨(s, X - c s), ⟨hs, subset_closure hnz⟩, ?_⟩
      dsimp only
      abel
    simp only [F, hz, zero_mul]
  have hi := hasDerivAt_integral hF t hK hoff
  have hdF (X : Coord n) : fderiv ℝ F (t, X) (1, 0) =
      φ (X - c t) * deriv (fun s => ρ s X) t -
        fderiv ℝ φ (X - c t) (deriv c t) * ρ t X := by
    have hdiff : HasFDerivAt F (fderiv ℝ F (t, X)) (t, X) :=
      (hF.differentiable (by norm_num) (t, X)).hasFDerivAt
    have hline : HasDerivAt (fun s => F (s, X)) (fderiv ℝ F (t, X) (1, 0)) t := by
      simpa only [Function.comp_def, id_eq] using
        hdiff.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t X))
    have hρX : ContDiff ℝ 1 (fun s => ρ s X) := hρ.comp (contDiff_id.prodMk contDiff_const)
    have harg := (hasDerivAt_const t X).sub ((hc.differentiable (by norm_num) t).hasDerivAt)
    have hφX := (hφ.differentiable (by norm_num) (X - c t)).hasFDerivAt.comp_hasDerivAt t harg
    have hprod := hφX.mul ((hρX.differentiable (by norm_num) t).hasDerivAt)
    have hval := hline.unique hprod
    simp only [zero_sub, map_neg, Function.comp_apply, Pi.sub_apply] at hval
    rw [hval]
    ring
  have heq : (∫ X, fderiv ℝ F (t, X) (1, 0)) =
      ∫ X, φ (X - c t) * deriv (fun s => ρ s X) t -
        fderiv ℝ φ (X - c t) (deriv c t) * ρ t X :=
    integral_congr_ae (Filter.Eventually.of_forall hdF)
  rw [heq] at hi
  exact hi

end VelocityDetection.CompactIntegral
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_TailSpace
attribute [-instance] _root_.OAI.VelocityDetection.PeriodicSpace.Jets.instNormedAddCommGroupSubtypeDataMemSubmoduleRealCompatibleJets _root_.OAI.VelocityDetection.TailSpace.Jets.instCompleteSpaceSubtypeDataMemSubmoduleRealCompatibleJets _root_.OAI.VelocityDetection.TailSpace.Jets.instNormedAddCommGroupSubtypeDataMemSubmoduleRealCompatibleJets _root_.OAI.VelocityDetection.TailSpace.Jets.instNormedSpaceRealSubtypeDataMemSubmoduleCompatibleJets _root_.OAI.VelocityDetection.TailSpace.instCompleteSpaceSubtypeProdZeroAtInftyContinuousMapCoordRealAEEqFunVolumeMemAddSubgroupLpOfNatENNRealSubmoduleCompatible
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection.TailSpace
open scoped BigOperators Topology ContDiff
open Set Function Filter
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ContDiff
open scoped Topology ContDiff BigOperators
open scoped Topology ContDiff ZeroAtInfty

theorem coeFn_toL2 {n : ℕ} (v : compatible n) :
    (fun X => toL2 n v X) =ᵐ[volume] (fun X => v.val.1 X) := by
  exact (member_memLp v).coeFn_toLp

end VelocityDetection.TailSpace
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_JointCalculus
attribute [-instance] _root_.OAI.VelocityDetection.TailSpace.Jets.instCompleteSpaceSubtypeDataMemSubmoduleRealCompatibleJets _root_.OAI.VelocityDetection.TailSpace.Jets.instNormedAddCommGroupSubtypeDataMemSubmoduleRealCompatibleJets _root_.OAI.VelocityDetection.TailSpace.Jets.instNormedSpaceRealSubtypeDataMemSubmoduleCompatibleJets _root_.OAI.VelocityDetection.TailSpace.instCompleteSpaceSubtypeProdZeroAtInftyContinuousMapCoordRealAEEqFunVolumeMemAddSubgroupLpOfNatENNRealSubmoduleCompatible
attribute [-simp] _root_.OAI.VelocityDetection.Cylinder.join_split _root_.OAI.VelocityDetection.HeatKernels.integral_kernel _root_.OAI.VelocityDetection.HeatKernels.integral_normal _root_.OAI.VelocityDetection.HeatKernels.normal_two_neg _root_.OAI.VelocityDetection.JointCalculus.horizontalLinear_apply _root_.OAI.VelocityDetection.JointCalculus.projection_apply _root_.OAI.VelocityDetection.MildScalar.SupportedData.curve_apply _root_.OAI.VelocityDetection.MildScalar.SupportedData.jets_value _root_.OAI.VelocityDetection.MildScalar.driftKernel_apply _root_.OAI.VelocityDetection.MildScalar.extend_lowerCurve _root_.OAI.VelocityDetection.MildScalar.lowerCurve_apply _root_.OAI.VelocityDetection.MildScalar.shortCurve_apply _root_.OAI.VelocityDetection.MildScalar.valueTailL_apply _root_.OAI.VelocityDetection.Observation.horizontal_join _root_.OAI.VelocityDetection.PeriodicMild.PeriodicData.jets_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.averageL_apply _root_.OAI.VelocityDetection.PeriodicSpace.Jets.average_zero_scale _root_.OAI.VelocityDetection.PeriodicSpace.Jets.differentiate_average _root_.OAI.VelocityDetection.PeriodicSpace.Jets.differentiate_translate _root_.OAI.VelocityDetection.PeriodicSpace.Jets.evaluate_apply _root_.OAI.VelocityDetection.PeriodicSpace.Jets.glue_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_smul _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_zero _root_.OAI.VelocityDetection.PeriodicSpace.Jets.norm_translate _root_.OAI.VelocityDetection.PeriodicSpace.Jets.restrict_ofPeriodicCurve _root_.OAI.VelocityDetection.PeriodicSpace.Jets.restrict_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_entry _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_zero _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofPeriodicCurve _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofSmoothPeriodic _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofValue _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_product _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_smul _root_.OAI.VelocityDetection.PeriodicSpace.Jets.wordPartial_cons _root_.OAI.VelocityDetection.PeriodicSpace.Jets.wordPartial_nil _root_.OAI.VelocityDetection.PeriodicSpace.cover_add _root_.OAI.VelocityDetection.PeriodicSpace.cover_sub _root_.OAI.VelocityDetection.PeriodicSpace.cover_zero _root_.OAI.VelocityDetection.PeriodicSpace.mul_apply _root_.OAI.VelocityDetection.PeriodicSpace.norm_realLift _root_.OAI.VelocityDetection.PeriodicSpace.norm_translate _root_.OAI.VelocityDetection.PeriodicSpace.realLift_add _root_.OAI.VelocityDetection.PeriodicSpace.realLift_apply _root_.OAI.VelocityDetection.PeriodicSpace.realLift_neg _root_.OAI.VelocityDetection.PeriodicSpace.realLift_ofPeriodic _root_.OAI.VelocityDetection.PeriodicSpace.realLift_smul _root_.OAI.VelocityDetection.PeriodicSpace.realLift_sub _root_.OAI.VelocityDetection.PeriodicSpace.realLift_zero _root_.OAI.VelocityDetection.PeriodicSpace.translate_add _root_.OAI.VelocityDetection.PeriodicSpace.translate_apply _root_.OAI.VelocityDetection.PeriodicSpace.translate_zero _root_.OAI.VelocityDetection.Periodization.lattice_add _root_.OAI.VelocityDetection.Periodization.lattice_zero _root_.OAI.VelocityDetection.RoutingArray.driftData_scalar _root_.OAI.VelocityDetection.SmoothProfiles.impulseData_scalar _root_.OAI.VelocityDetection.TailSpace.Jets.averageL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.average_zero_scale _root_.OAI.VelocityDetection.TailSpace.Jets.differentiateL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_average _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_entry _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_heat _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_translate _root_.OAI.VelocityDetection.TailSpace.Jets.entry_ofSmoothCompact _root_.OAI.VelocityDetection.TailSpace.Jets.evaluate_apply _root_.OAI.VelocityDetection.TailSpace.Jets.glue_value _root_.OAI.VelocityDetection.TailSpace.Jets.gradient_add _root_.OAI.VelocityDetection.TailSpace.Jets.gradient_smul _root_.OAI.VelocityDetection.TailSpace.Jets.gradient_zero _root_.OAI.VelocityDetection.TailSpace.Jets.heatExtension_of_nonneg _root_.OAI.VelocityDetection.TailSpace.Jets.heat_zero _root_.OAI.VelocityDetection.TailSpace.Jets.laplaceL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.laplace_heat _root_.OAI.VelocityDetection.TailSpace.Jets.norm_translate _root_.OAI.VelocityDetection.TailSpace.Jets.productL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.restrictL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_entry _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_product _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_restrict _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_value _root_.OAI.VelocityDetection.TailSpace.Jets.translate_add _root_.OAI.VelocityDetection.TailSpace.Jets.translate_entry _root_.OAI.VelocityDetection.TailSpace.Jets.translate_value _root_.OAI.VelocityDetection.TailSpace.Jets.translate_zero _root_.OAI.VelocityDetection.TailSpace.Jets.value_add _root_.OAI.VelocityDetection.TailSpace.Jets.value_ofSmoothCompact _root_.OAI.VelocityDetection.TailSpace.Jets.value_ofSupportedCurve _root_.OAI.VelocityDetection.TailSpace.Jets.value_ofValue _root_.OAI.VelocityDetection.TailSpace.Jets.value_product _root_.OAI.VelocityDetection.TailSpace.Jets.value_smul _root_.OAI.VelocityDetection.TailSpace.Jets.wordPartial_cons _root_.OAI.VelocityDetection.TailSpace.Jets.wordPartial_nil _root_.OAI.VelocityDetection.TailSpace.eval_apply _root_.OAI.VelocityDetection.TailSpace.mul_apply _root_.OAI.VelocityDetection.TailSpace.norm_translate _root_.OAI.VelocityDetection.TailSpace.ofCompact_apply _root_.OAI.VelocityDetection.TailSpace.toC0_apply _root_.OAI.VelocityDetection.TailSpace.toL1_apply _root_.OAI.VelocityDetection.TailSpace.translate_add _root_.OAI.VelocityDetection.TailSpace.translate_apply _root_.OAI.VelocityDetection.TailSpace.translate_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection.JointCalculus
open scoped BigOperators Topology ContDiff
open Set Function Filter
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ContDiff
open scoped Topology ContDiff BigOperators
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem compactSupport_dAlong (v : E) {f : E → F} (hf : HasCompactSupport f) :
    HasCompactSupport (dAlong v f) := hf.fderiv_apply ℝ v

theorem timeD_eq {n : ℕ} {f : ScalarField n}
    (hf : ContDiff ℝ ∞ (uncurry f)) {t : ℝ} (ht : 0 ≤ t) (X : Coord n) :
    timeD f t X = dAlong (1, 0) (uncurry f) (t, X) := by
  have hline : HasDerivAt (fun s => f s X) (dAlong (1, 0) (uncurry f) (t, X)) t := by
    simpa only [comp_def, dAlong, uncurry_apply_pair, id_eq] using
      ((hf.differentiable (by simp) (t, X)).hasFDerivAt.comp_hasDerivAt t
        ((hasDerivAt_id t).prodMk (hasDerivAt_const t X)))
  exact hline.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 t ht)

theorem residual_eq_horizontalResidual (ν : ℝ) {a : VectorField 2}
    (ha : ContDiff ℝ ∞ (uncurry a)) {t : ℝ} (ht : 0 ≤ t) (X : Coord 2) :
    residual ν (uncurry a) (t, X) = horizontalResidual ν a t X := by
  ext i
  have h (j : Fin 2) : ContDiff ℝ ∞ (uncurry (fun t X => a t X j)) :=
    (contDiff_apply ℝ ℝ j).comp ha
  have heq (j : Fin 2) : uncurry (spatialD j (fun t X => a t X i)) =
      dAlong (0, Pi.single j 1) (fun p => a p.1 p.2 i) :=
    funext fun q => spatialD_eq (h i) j q.1 q.2
  have hs (j : Fin 2) : ContDiff ℝ ∞ (uncurry (spatialD j (fun t X => a t X i))) := by
    rw [heq]; exact contDiff_dAlong _ (h i)
  simp only [horizontalResidual, advection, laplacian, Fin.sum_univ_two,
    timeD_eq (h i) ht, spatialD_eq (h i), spatialD_eq (hs 0), spatialD_eq (hs 1), heq,
    residual]
  rw [show uncurry (fun s y => a s y i) = (fun p : ℝ × Coord 2 => a p.1 p.2 i) from rfl]
  rw [show uncurry a = (fun p : ℝ × Coord 2 => a p.1 p.2) from rfl]
  ring

theorem eventuallyEq_residual (ν : ℝ) {a b : ℝ × Coord 2 → Coord 2} {q : ℝ × Coord 2}
    (h : a =ᶠ[𝓝 q] b) : residual ν a =ᶠ[𝓝 q] residual ν b := by
  have hi (i : Fin 2) : (fun p => a p i) =ᶠ[𝓝 q] (fun p => b p i) :=
    h.mono (fun _ h => congrFun h i)
  have ht (i : Fin 2) := eventuallyEq_dAlong (1, 0) (hi i)
  have hx (i j : Fin 2) := eventuallyEq_dAlong (0, Pi.single j 1) (hi i)
  have hxx (i j : Fin 2) := eventuallyEq_dAlong (0, Pi.single j 1) (hx i j)
  have hh (i : Fin 2) : (fun p => residual ν a p i) =ᶠ[𝓝 q] (fun p => residual ν b p i) :=
    ((ht i).add ((hi 0).mul (hx i 0)) |>.add ((hi 1).mul (hx i 1))).sub
      (EventuallyEq.rfl.mul ((hxx i 0).add (hxx i 1)))
  filter_upwards [hh 0, hh 1] with p hp0 hp1
  ext i
  fin_cases i
  · exact hp0
  · exact hp1

theorem compactSupport_residual (ν : ℝ) {a : ℝ × Coord 2 → Coord 2}
    (ha : HasCompactSupport a) : HasCompactSupport (residual ν a) := by
  have h (i : Fin 2) : HasCompactSupport (fun p => a p i) :=
    ha.comp_left (g := fun v : Coord 2 => v i) rfl
  have hc (i : Fin 2) : HasCompactSupport (fun p => residual ν a p i) := by
    exact (((compactSupport_dAlong _ (h i)).add (h 0).mul_right).add (h 1).mul_right).sub
      (((compactSupport_dAlong _ (compactSupport_dAlong _ (h i))).add
        (compactSupport_dAlong _ (compactSupport_dAlong _ (h i)))).mul_left)
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_iUnion hc)
  intro q hq
  have hi : ∃ i, residual ν a q i ≠ 0 := by
    by_contra! hi
    exact hq (funext hi)
  obtain ⟨i, hi⟩ := hi
  exact mem_iUnion.mpr ⟨i, subset_closure hi⟩

end VelocityDetection.JointCalculus
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_UniformDerivativesFderiv
attribute [-instance] _root_.OAI.VelocityDetection.TailSpace.Jets.instCompleteSpaceSubtypeDataMemSubmoduleRealCompatibleJets _root_.OAI.VelocityDetection.TailSpace.Jets.instNormedAddCommGroupSubtypeDataMemSubmoduleRealCompatibleJets _root_.OAI.VelocityDetection.TailSpace.Jets.instNormedSpaceRealSubtypeDataMemSubmoduleCompatibleJets _root_.OAI.VelocityDetection.TailSpace.instCompleteSpaceSubtypeProdZeroAtInftyContinuousMapCoordRealAEEqFunVolumeMemAddSubgroupLpOfNatENNRealSubmoduleCompatible
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection.UniformDerivatives
open scoped BigOperators Topology ContDiff
open Set Function Filter
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ContDiff
open scoped Topology ContDiff BigOperators
open JointCalculus
variable {I E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem Bounded.fderiv {f : I → E → F} (hf : Bounded f) :
    Bounded (fun a => fderiv ℝ (f a)) := by
  intro n
  obtain ⟨C, hC, hc⟩ := hf (n + 1)
  refine ⟨C, hC, fun a x => ?_⟩
  simpa only [norm_iteratedFDeriv_fderiv] using hc a x

theorem Bounded.dAlong {f : I → E → F} (hf : ∀ a, ContDiff ℝ ∞ (f a))
    (hfb : Bounded f) (v : E) : Bounded (fun a => JointCalculus.dAlong v (f a)) := by
  intro n
  obtain ⟨C, hC, hc⟩ := hfb.fderiv n
  refine ⟨‖v‖ * C, mul_nonneg (norm_nonneg _) hC, fun a x => ?_⟩
  apply (norm_iteratedFDeriv_clm_apply_const
    (contDiff_infty_iff_fderiv.mp (hf a)).2.contDiffAt (by exact_mod_cast le_top)).trans
  exact mul_le_mul_of_nonneg_left (hc a x) (norm_nonneg _)

theorem const (c : F) : Bounded (fun _ : I => fun _ : E => c) := by
  intro n
  refine ⟨‖c‖, norm_nonneg _, fun _ x => ?_⟩
  cases n with
  | zero => simp
  | succ n => simp [iteratedFDeriv_succ_const]

theorem Bounded.residual (ν : ℝ) {a : ℝ × Coord 2 → Coord 2}
    (ha : ContDiff ℝ ∞ a) (hb : ∀ i, Bounded (fun _ : Unit => fun q => a q i)) (i : Fin 2) :
    Bounded (fun _ : Unit => fun q => residual ν a q i) := by
  have hs (j : Fin 2) (_ : Unit) : ContDiff ℝ ∞ (fun q => a q j) := (contDiff_apply ℝ ℝ j).comp ha
  have hdt := (hb i).dAlong (hs i) (1, 0)
  have hdx (j : Fin 2) := (hb i).dAlong (hs i) (0, Pi.single j 1)
  have hxs (j : Fin 2) (_ : Unit) := contDiff_dAlong (0, Pi.single j 1) (hs i ())
  have hdxx (j : Fin 2) := (hdx j).dAlong (hxs j) (0, Pi.single j 1)
  have htS (_ : Unit) := contDiff_dAlong (1, 0) (hs i ())
  have hnn (j : Fin 2) (_ : Unit) := contDiff_dAlong (0, Pi.single j 1) (hxs j ())
  have hadv0 := (hb 0).mul (hs 0) (hxs 0) (hdx 0)
  have hadv1 := (hb 1).mul (hs 1) (hxs 1) (hdx 1)
  have hA0 (_ : Unit) := (hs 0 ()).mul (hxs 0 ())
  have hA1 (_ : Unit) := (hs 1 ()).mul (hxs 1 ())
  have hV := hdt.add htS hA0 hadv0 |>.add
    (fun _ => (htS ()).add (hA0 ())) hA1 hadv1
  have hL := (hdxx 0).add (hnn 0) (hnn 1) (hdxx 1)
  have hD := (const (I := Unit) (E := ℝ × Coord 2) ν).mul (fun _ => contDiff_const)
    (fun _ => (hnn 0 ()).add (hnn 1 ())) hL
  exact hV.sub (fun _ => ((htS ()).add (hA0 ())).add (hA1 ()))
    (fun _ => contDiff_const.mul ((hnn 0 ()).add (hnn 1 ()))) hD

end VelocityDetection.UniformDerivatives
end

noncomputable section
namespace VelocityDetection.UniformDerivatives
open scoped BigOperators Topology ContDiff
open Set Function Filter
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ContDiff
open scoped Topology ContDiff BigOperators
variable {I E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem Bounded.postcomp {f : I → E → F} (hf : ∀ a, ContDiff ℝ ∞ (f a))
    (hb : Bounded f) (L : F →L[ℝ] G) : Bounded (fun a x => L (f a x)) := by
  intro n
  obtain ⟨C, hC, hc⟩ := hb n
  refine ⟨‖L‖ * C, mul_nonneg (norm_nonneg _) hC, fun a x => ?_⟩
  change ‖iteratedFDeriv ℝ n (L ∘ f a) x‖ ≤ ‖L‖ * C
  rw [
    L.iteratedFDeriv_comp_left (hf a).contDiffAt (by exact_mod_cast le_top)]
  exact (L.norm_compContinuousMultilinearMap_le _).trans
    (mul_le_mul_of_nonneg_left (hc a x) (norm_nonneg _))

theorem Bounded.finset_sum {J : Type*} (s : Finset J) {f : J → I → E → F}
    (hf : ∀ j a, ContDiff ℝ ∞ (f j a)) (hb : ∀ j, Bounded (f j)) :
    Bounded (fun a x => ∑ j ∈ s, f j a x) := by
  intro n
  choose C hC hc using fun j => hb j n
  refine ⟨∑ j ∈ s, C j, Finset.sum_nonneg (fun j _ => hC j), fun a x => ?_⟩
  change ‖iteratedFDeriv ℝ n (fun y => ∑ j ∈ s, f j a y) x‖ ≤ ∑ j ∈ s, C j
  rw [show (fun y => ∑ j ∈ s, f j a y) = ∑ j ∈ s, f j a by
    ext y; simp only [Finset.sum_apply], iteratedFDeriv_sum_apply]
  · exact (norm_sum_le _ _).trans (Finset.sum_le_sum (fun j _ => hc j a x))
  · intro j _
    exact (contDiff_infty.mp (hf j a) n).contDiffAt

theorem Bounded.pi {J : Type*} [Fintype J] {f : I → E → J → ℝ}
    (hf : ∀ a j, ContDiff ℝ ∞ (fun x => f a x j))
    (hb : ∀ j, Bounded (fun a x => f a x j)) : Bounded f := by
  classical
  have hinj (j : J) : Bounded (fun a x => (Pi.single j (f a x j) : J → ℝ)) := by
    let L : ℝ →L[ℝ] (J → ℝ) := ContinuousLinearMap.single ℝ (fun _ : J => ℝ) j
    have h := Bounded.postcomp (f := fun a x => f a x j) (fun a => hf a j) (hb j) L
    exact h
  have hs (j : J) (a : I) : ContDiff ℝ ∞ (fun x => (Pi.single j (f a x j) : J → ℝ)) :=
    (ContinuousLinearMap.single ℝ (fun _ : J => ℝ) j).contDiff.comp (hf a j)
  have h := Bounded.finset_sum Finset.univ hs hinj
  simpa only [Finset.univ_sum_single] using h

end VelocityDetection.UniformDerivatives
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_CylinderMeasure
attribute [-instance] _root_.OAI.VelocityDetection.PeriodicSpace.Jets.instNormedAddCommGroupSubtypeDataMemSubmoduleRealCompatibleJets _root_.OAI.VelocityDetection.TailSpace.Jets.instCompleteSpaceSubtypeDataMemSubmoduleRealCompatibleJets _root_.OAI.VelocityDetection.TailSpace.Jets.instNormedAddCommGroupSubtypeDataMemSubmoduleRealCompatibleJets _root_.OAI.VelocityDetection.TailSpace.Jets.instNormedSpaceRealSubtypeDataMemSubmoduleCompatibleJets _root_.OAI.VelocityDetection.TailSpace.instCompleteSpaceSubtypeProdZeroAtInftyContinuousMapCoordRealAEEqFunVolumeMemAddSubgroupLpOfNatENNRealSubmoduleCompatible
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection.Cylinder
open scoped BigOperators Topology ContDiff
open Set Function Filter
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ContDiff
open scoped Topology ContDiff BigOperators
open scoped Topology ContDiff ZeroAtInfty

theorem coeFn_liftL2 (f : Lp ℝ 2 (volume : Measure (Coord 2))) :
    (fun x => liftL2 f x) =ᵐ[measure] (fun x => f x.1) :=
  Lp.coeFn_compMeasurePreserving f measurePreserving_horizontal

theorem liftL2_rep {f : Coord 2 → ℝ} {F : Lp ℝ 2 (volume : Measure (Coord 2))}
    (hF : (fun X => F X) =ᵐ[volume] f) :
    (fun x => liftL2 F x) =ᵐ[measure] (fun x => f x.1) :=
  (coeFn_liftL2 F).trans (measurePreserving_horizontal.quasiMeasurePreserving.ae_eq_comp hF)

theorem memLp_lift {f : Coord 2 → ℝ} (hf : MemLp f 2 volume) :
    MemLp (fun x : Space => f x.1) 2 measure :=
  hf.comp_measurePreserving measurePreserving_horizontal

theorem coeFn_tailsToL2 (f : TailSpace.compatible 2) :
    (fun x => tailsToL2 f x) =ᵐ[measure] (fun x => f.val.1 x.1) :=
  liftL2_rep (TailSpace.coeFn_toL2 f)

end VelocityDetection.Cylinder
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_TailDifferentiability
attribute [-instance] _root_.OAI.VelocityDetection.PeriodicSpace.Jets.instNormedAddCommGroupSubtypeDataMemSubmoduleRealCompatibleJets _root_.OAI.VelocityDetection.TailSpace.Jets.instCompleteSpaceSubtypeDataMemSubmoduleRealCompatibleJets _root_.OAI.VelocityDetection.TailSpace.Jets.instNormedAddCommGroupSubtypeDataMemSubmoduleRealCompatibleJets _root_.OAI.VelocityDetection.TailSpace.Jets.instNormedSpaceRealSubtypeDataMemSubmoduleCompatibleJets _root_.OAI.VelocityDetection.TailSpace.instCompleteSpaceSubtypeProdZeroAtInftyContinuousMapCoordRealAEEqFunVolumeMemAddSubgroupLpOfNatENNRealSubmoduleCompatible
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection.TailSpace
open scoped BigOperators Topology ContDiff
open Set Function Filter
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ContDiff
open scoped Topology ContDiff BigOperators
open scoped Topology ContDiff ZeroAtInfty

theorem ContinuousTails.integrable {f : ScalarField 2} (hf : ContinuousTails f) (t : ℝ) :
    Integrable (f t) := by
  obtain ⟨F, -, hr⟩ := hf
  have H : (fun X => (F t).val.2 X) =ᵐ[volume] (f t) := by
    have ht : (fun X => (F t).val.2 X) =ᵐ[volume] (fun X => (F t).val.1 X) := (F t).property
    simpa only [hr] using ht
  exact (L1.integrable_coeFn (F t).val.2).congr H

theorem ContinuousTails.memLp {f : ScalarField 2} (hf : ContinuousTails f) (t : ℝ) :
    MemLp (f t) 2 volume := by
  obtain ⟨F, -, hr⟩ := hf
  simpa only [hr] using member_memLp (F t)

theorem ContinuousTails.cylinderL2 {f : ScalarField 2} (hf : ContinuousTails f) (T : ℝ) :
    Cylinder.continuousL2On (fun t x => f t x.1) T := by
  obtain ⟨F, hF, hr⟩ := hf
  refine ⟨fun t => Cylinder.tailsToL2 (F t),
    Cylinder.tailsToL2.continuous.comp_continuousOn (hF.mono Icc_subset_Ici_self), ?_⟩
  intro t _
  simpa only [hr] using Cylinder.coeFn_tailsToL2 (F t)

theorem ContinuousTails.bounded {f : ScalarField 2} (hf : ContinuousTails f)
    {T : ℝ} (hT : 0 ≤ T) : ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Icc 0 T, ∀ X, |f t X| ≤ B := by
  obtain ⟨F, hF, hr⟩ := hf
  obtain ⟨s, hs, hmax⟩ := isCompact_Icc.exists_isMaxOn (f := fun t => ‖F t‖) (nonempty_Icc.mpr hT)
    (ContinuousOn.norm (E := compatible 2) (hF.mono Icc_subset_Ici_self))
  refine ⟨‖F s‖, norm_nonneg (F s), fun t ht X => ?_⟩
  calc
    |f t X| = ‖(F t).val.1 X‖ := by rw [hr]; rfl
    _ ≤ ‖(F t).val.1‖ := BoundedContinuousFunction.norm_coe_le_norm (F t).val.1.toBCF X
    _ ≤ ‖F t‖ := norm_fst_le (F t).val
    _ ≤ ‖F s‖ := hmax ht

theorem C1Tails.continuous {f : ScalarField 2} (hf : C1Tails f) : ContinuousTails f := by
  obtain ⟨F, dF, hF, -, hr, -⟩ := hf
  exact ⟨F, hF, hr⟩

theorem hasDerivWithinAt_eval {F dF : ℝ → compatible 2} {t : ℝ}
    (hF : HasDerivWithinAt F (dF t) (Ici 0) t) (X : Coord 2) :
    HasDerivWithinAt (fun s => (F s).val.1 X) ((dF t).val.1 X) (Ici 0) t := by
  have hh : HasFDerivAt (eval X) (eval X) (F t) := (eval X).hasFDerivAt (x := F t)
  exact HasFDerivAt.comp_hasDerivWithinAt (F := compatible 2) (E := ℝ) t hh hF

theorem C1Tails.cylinderC1 {f : ScalarField 2} (hf : C1Tails f) (T : ℝ) :
    ∃ G dG : ℝ → Cylinder.L2Space,
      ContinuousOn G (Icc 0 T) ∧ ContinuousOn dG (Icc 0 T) ∧
      (∀ t ∈ Icc 0 T, (fun x => G t x) =ᵐ[Cylinder.measure] (fun x => f t x.1)) ∧
      (∀ t ∈ Icc 0 T, (fun x => dG t x) =ᵐ[Cylinder.measure] (fun x => timeD f t x.1)) ∧
      (∀ t ∈ Icc 0 T, HasDerivWithinAt G (dG t) (Icc 0 T) t) := by
  obtain ⟨F, dF, hF, hdF, hr, hder⟩ := hf
  refine ⟨fun t => Cylinder.tailsToL2 (F t), fun t => Cylinder.tailsToL2 (dF t),
    Cylinder.tailsToL2.continuous.comp_continuousOn (hF.mono Icc_subset_Ici_self),
    Cylinder.tailsToL2.continuous.comp_continuousOn (hdF.mono Icc_subset_Ici_self), ?_, ?_, ?_⟩
  · intro t ht
    simpa only [hr] using Cylinder.coeFn_tailsToL2 (F t)
  · intro t ht
    have hr' (X : Coord 2) : (dF t).val.1 X = timeD f t X := by
      have hd : HasDerivWithinAt (fun s => f s X) ((dF t).val.1 X) (Ici 0) t := by
        simpa only [hr] using hasDerivWithinAt_eval (hder t ht.1) X
      exact (hd.derivWithin (uniqueDiffOn_Ici 0 t ht.1)).symm
    simpa only [hr'] using Cylinder.coeFn_tailsToL2 (dF t)
  · intro t ht
    have hh : HasFDerivAt Cylinder.tailsToL2 Cylinder.tailsToL2 (F t) :=
      Cylinder.tailsToL2.hasFDerivAt (x := F t)
    exact (HasFDerivAt.comp_hasDerivWithinAt (F := compatible 2) (E := Cylinder.L2Space)
      t hh (hder t ht.1)).mono Icc_subset_Ici_self

theorem continuousTails_zero : ContinuousTails (fun _ _ => 0) :=
  ⟨fun _ => 0, continuousOn_const, fun _ _ => rfl⟩

end VelocityDetection.TailSpace
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_CompactTails
attribute [-instance] _root_.OAI.VelocityDetection.PeriodicSpace.Jets.instCompleteSpaceSubtypeDataMemSubmoduleRealCompatibleJets _root_.OAI.VelocityDetection.PeriodicSpace.Jets.instNormedAddCommGroupSubtypeDataMemSubmoduleRealCompatibleJets _root_.OAI.VelocityDetection.PeriodicSpace.Jets.instNormedSpaceRealSubtypeDataMemSubmoduleCompatibleJets _root_.OAI.VelocityDetection.TailSpace.Jets.instCompleteSpaceSubtypeDataMemSubmoduleRealCompatibleJets _root_.OAI.VelocityDetection.TailSpace.Jets.instNormedAddCommGroupSubtypeDataMemSubmoduleRealCompatibleJets _root_.OAI.VelocityDetection.TailSpace.Jets.instNormedSpaceRealSubtypeDataMemSubmoduleCompatibleJets
attribute [-simp] _root_.OAI.VelocityDetection.HeatKernels.integral_kernel _root_.OAI.VelocityDetection.HeatKernels.integral_normal _root_.OAI.VelocityDetection.HeatKernels.normal_two_neg _root_.OAI.VelocityDetection.JointCalculus.horizontalLinear_apply _root_.OAI.VelocityDetection.JointCalculus.projection_apply _root_.OAI.VelocityDetection.MildScalar.SupportedData.curve_apply _root_.OAI.VelocityDetection.MildScalar.SupportedData.jets_value _root_.OAI.VelocityDetection.MildScalar.driftKernel_apply _root_.OAI.VelocityDetection.MildScalar.extend_lowerCurve _root_.OAI.VelocityDetection.MildScalar.lowerCurve_apply _root_.OAI.VelocityDetection.MildScalar.shortCurve_apply _root_.OAI.VelocityDetection.MildScalar.valueTailL_apply _root_.OAI.VelocityDetection.Observation.horizontal_join _root_.OAI.VelocityDetection.PeriodicMild.PeriodicData.jets_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.averageL_apply _root_.OAI.VelocityDetection.PeriodicSpace.Jets.average_zero_scale _root_.OAI.VelocityDetection.PeriodicSpace.Jets.differentiate_average _root_.OAI.VelocityDetection.PeriodicSpace.Jets.differentiate_translate _root_.OAI.VelocityDetection.PeriodicSpace.Jets.evaluate_apply _root_.OAI.VelocityDetection.PeriodicSpace.Jets.glue_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_smul _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_zero _root_.OAI.VelocityDetection.PeriodicSpace.Jets.norm_translate _root_.OAI.VelocityDetection.PeriodicSpace.Jets.restrict_ofPeriodicCurve _root_.OAI.VelocityDetection.PeriodicSpace.Jets.restrict_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_entry _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_zero _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofPeriodicCurve _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofSmoothPeriodic _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofValue _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_product _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_smul _root_.OAI.VelocityDetection.PeriodicSpace.Jets.wordPartial_cons _root_.OAI.VelocityDetection.PeriodicSpace.Jets.wordPartial_nil _root_.OAI.VelocityDetection.PeriodicSpace.cover_add _root_.OAI.VelocityDetection.PeriodicSpace.cover_sub _root_.OAI.VelocityDetection.PeriodicSpace.cover_zero _root_.OAI.VelocityDetection.PeriodicSpace.mul_apply _root_.OAI.VelocityDetection.PeriodicSpace.norm_realLift _root_.OAI.VelocityDetection.PeriodicSpace.norm_translate _root_.OAI.VelocityDetection.PeriodicSpace.realLift_add _root_.OAI.VelocityDetection.PeriodicSpace.realLift_apply _root_.OAI.VelocityDetection.PeriodicSpace.realLift_neg _root_.OAI.VelocityDetection.PeriodicSpace.realLift_ofPeriodic _root_.OAI.VelocityDetection.PeriodicSpace.realLift_smul _root_.OAI.VelocityDetection.PeriodicSpace.realLift_sub _root_.OAI.VelocityDetection.PeriodicSpace.realLift_zero _root_.OAI.VelocityDetection.PeriodicSpace.translate_add _root_.OAI.VelocityDetection.PeriodicSpace.translate_apply _root_.OAI.VelocityDetection.PeriodicSpace.translate_zero _root_.OAI.VelocityDetection.Periodization.lattice_add _root_.OAI.VelocityDetection.Periodization.lattice_zero _root_.OAI.VelocityDetection.RoutingArray.driftData_scalar _root_.OAI.VelocityDetection.SmoothProfiles.impulseData_scalar _root_.OAI.VelocityDetection.TailSpace.Jets.averageL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.average_zero_scale _root_.OAI.VelocityDetection.TailSpace.Jets.differentiateL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_average _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_entry _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_heat _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_translate _root_.OAI.VelocityDetection.TailSpace.Jets.entry_ofSmoothCompact _root_.OAI.VelocityDetection.TailSpace.Jets.evaluate_apply _root_.OAI.VelocityDetection.TailSpace.Jets.glue_value _root_.OAI.VelocityDetection.TailSpace.Jets.gradient_add _root_.OAI.VelocityDetection.TailSpace.Jets.gradient_smul _root_.OAI.VelocityDetection.TailSpace.Jets.gradient_zero _root_.OAI.VelocityDetection.TailSpace.Jets.heatExtension_of_nonneg _root_.OAI.VelocityDetection.TailSpace.Jets.heat_zero _root_.OAI.VelocityDetection.TailSpace.Jets.laplaceL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.laplace_heat _root_.OAI.VelocityDetection.TailSpace.Jets.norm_translate _root_.OAI.VelocityDetection.TailSpace.Jets.productL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.restrictL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_entry _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_product _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_restrict _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_value _root_.OAI.VelocityDetection.TailSpace.Jets.translate_add _root_.OAI.VelocityDetection.TailSpace.Jets.translate_entry _root_.OAI.VelocityDetection.TailSpace.Jets.translate_value _root_.OAI.VelocityDetection.TailSpace.Jets.translate_zero _root_.OAI.VelocityDetection.TailSpace.Jets.value_add _root_.OAI.VelocityDetection.TailSpace.Jets.value_ofSmoothCompact _root_.OAI.VelocityDetection.TailSpace.Jets.value_ofSupportedCurve _root_.OAI.VelocityDetection.TailSpace.Jets.value_ofValue _root_.OAI.VelocityDetection.TailSpace.Jets.value_product _root_.OAI.VelocityDetection.TailSpace.Jets.value_smul _root_.OAI.VelocityDetection.TailSpace.Jets.wordPartial_cons _root_.OAI.VelocityDetection.TailSpace.Jets.wordPartial_nil _root_.OAI.VelocityDetection.TailSpace.mul_apply _root_.OAI.VelocityDetection.TailSpace.norm_translate _root_.OAI.VelocityDetection.TailSpace.toC0_apply _root_.OAI.VelocityDetection.TailSpace.toL1_apply _root_.OAI.VelocityDetection.TailSpace.translate_add _root_.OAI.VelocityDetection.TailSpace.translate_apply _root_.OAI.VelocityDetection.TailSpace.translate_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection.TailSpace
open scoped BigOperators Topology ContDiff
open Set Function Filter
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ContDiff
open scoped Topology ContDiff BigOperators
open scoped Topology ContDiff ZeroAtInfty

theorem hasDerivAt_intersection {F dF : ℝ → compatible 2}
    (hdF : Continuous dF)
    (hder : ∀ t X, HasDerivAt (fun s => (F s).val.1 X) ((dF t).val.1 X) t) (t : ℝ) :
    HasDerivAt F (dF t) t := by
  have heq (s : ℝ) : F s = F 0 + ∫ r in (0 : ℝ)..s, dF r := by
    apply ext_fun
    intro X
    change (F s).val.1 X = eval X (F 0 + ∫ r in (0 : ℝ)..s, dF r)
    rw [map_add]
    have hint : (∫ r in (0 : ℝ)..s, eval X (dF r)) = eval X (∫ r in (0 : ℝ)..s, dF r) :=
      ContinuousLinearMap.intervalIntegral_comp_comm (𝕜 := ℝ) (μ := volume) (E := compatible 2) (F := ℝ)
        (eval X) (Continuous.intervalIntegrable (E := compatible 2) hdF 0 s)
    rw [← hint]
    have hc : Continuous (fun r => (dF r).val.1 X) := (eval X).continuous.comp hdF
    have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun r (_ : r ∈ uIcc (0 : ℝ) s) => hder r X) (hc.intervalIntegrable 0 s)
    simp only [eval_apply]
    rw [hh]
    ring
  have hm : StronglyMeasurable dF := Continuous.stronglyMeasurable hdF
  have H := HasDerivAt.const_add (F := compatible 2) (F 0)
    (intervalIntegral.integral_hasDerivAt_right (E := compatible 2)
      (Continuous.intervalIntegrable (E := compatible 2) hdF 0 t)
      hm.stronglyMeasurableAtFilter hdF.continuousAt)
  exact HasDerivAt.congr_of_eventuallyEq (F := compatible 2) H (Filter.Eventually.of_forall heq)

theorem c1Tails_of_smooth_support {f : ScalarField 2}
    (hf : ContDiff ℝ ∞ (uncurry f)) (hs : LocalHorizontalSupport f) : C1Tails f := by
  let g : ScalarField 2 := fun t X => JointCalculus.dAlong (1, 0) (uncurry f) (t, X)
  have hg : ContDiff ℝ ∞ (uncurry g) := JointCalculus.contDiff_dAlong _ hf
  have hgs : LocalHorizontalSupport g := hs.dAlong _
  let F : ℝ → compatible 2 := fun t => ofCompact (f t)
    (hf.continuous.comp (continuous_const.prodMk continuous_id)) (hs.slice t)
  let dF : ℝ → compatible 2 := fun t => ofCompact (g t)
    (hg.continuous.comp (continuous_const.prodMk continuous_id)) (hgs.slice t)
  have hdF : Continuous dF := continuous_ofCompact_curve hg.continuous hgs
  refine ⟨F, dF, (continuous_ofCompact_curve hf.continuous hs).continuousOn,
    hdF.continuousOn, fun _ _ => rfl, ?_⟩
  intro t ht
  apply HasDerivAt.hasDerivWithinAt (𝕜 := ℝ) (F := compatible 2) (hasDerivAt_intersection hdF ?_ t)
  intro s X
  change HasDerivAt (fun r => f r X) (JointCalculus.dAlong (1, 0) (uncurry f) (s, X)) s
  simpa only [comp_def, JointCalculus.dAlong, uncurry_apply_pair, id_eq] using
    ((hf.differentiable (by simp) (s, X)).hasFDerivAt.comp_hasDerivAt s
      ((hasDerivAt_id s).prodMk (hasDerivAt_const s X)))

theorem spatial_c1Tails_of_smooth_support {f : ScalarField 2}
    (hf : ContDiff ℝ ∞ (uncurry f)) (hs : LocalHorizontalSupport f) (i : Fin 2) :
    C1Tails (spatialD i f) := by
  have hdiff : ContDiff ℝ ∞ (uncurry (spatialD i f)) := by
    have heq : uncurry (spatialD i f) = JointCalculus.dAlong (0, Pi.single i 1) (uncurry f) :=
      funext fun q => JointCalculus.spatialD_eq hf i q.1 q.2
    rw [heq]
    exact JointCalculus.contDiff_dAlong _ hf
  exact c1Tails_of_smooth_support hdiff (hs.spatialD hf i)

theorem second_continuousTails_of_smooth_support {f : ScalarField 2}
    (hf : ContDiff ℝ ∞ (uncurry f)) (hs : LocalHorizontalSupport f) (i k : Fin 2) :
    ContinuousTails (spatialD k (spatialD i f)) := by
  have hdiff : ContDiff ℝ ∞ (uncurry (spatialD i f)) := by
    have heq : uncurry (spatialD i f) = JointCalculus.dAlong (0, Pi.single i 1) (uncurry f) :=
      funext fun q => JointCalculus.spatialD_eq hf i q.1 q.2
    rw [heq]
    exact JointCalculus.contDiff_dAlong _ hf
  exact (spatial_c1Tails_of_smooth_support hdiff (hs.spatialD hf i) k).continuous

end VelocityDetection.TailSpace
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_Cutoff
attribute [-instance] _root_.OAI.VelocityDetection.TailSpace.Jets.instCompleteSpaceSubtypeDataMemSubmoduleRealCompatibleJets _root_.OAI.VelocityDetection.TailSpace.Jets.instNormedAddCommGroupSubtypeDataMemSubmoduleRealCompatibleJets _root_.OAI.VelocityDetection.TailSpace.Jets.instNormedSpaceRealSubtypeDataMemSubmoduleCompatibleJets _root_.OAI.VelocityDetection.TailSpace.instCompleteSpaceSubtypeProdZeroAtInftyContinuousMapCoordRealAEEqFunVolumeMemAddSubgroupLpOfNatENNRealSubmoduleCompatible
attribute [-simp] _root_.OAI.VelocityDetection.Cylinder.join_split _root_.OAI.VelocityDetection.HeatKernels.integral_kernel _root_.OAI.VelocityDetection.HeatKernels.integral_normal _root_.OAI.VelocityDetection.HeatKernels.normal_two_neg _root_.OAI.VelocityDetection.JointCalculus.horizontalLinear_apply _root_.OAI.VelocityDetection.JointCalculus.projection_apply _root_.OAI.VelocityDetection.MildScalar.SupportedData.curve_apply _root_.OAI.VelocityDetection.MildScalar.SupportedData.jets_value _root_.OAI.VelocityDetection.MildScalar.driftKernel_apply _root_.OAI.VelocityDetection.MildScalar.extend_lowerCurve _root_.OAI.VelocityDetection.MildScalar.lowerCurve_apply _root_.OAI.VelocityDetection.MildScalar.shortCurve_apply _root_.OAI.VelocityDetection.MildScalar.valueTailL_apply _root_.OAI.VelocityDetection.Observation.horizontal_join _root_.OAI.VelocityDetection.PeriodicMild.PeriodicData.jets_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.averageL_apply _root_.OAI.VelocityDetection.PeriodicSpace.Jets.average_zero_scale _root_.OAI.VelocityDetection.PeriodicSpace.Jets.differentiate_average _root_.OAI.VelocityDetection.PeriodicSpace.Jets.differentiate_translate _root_.OAI.VelocityDetection.PeriodicSpace.Jets.evaluate_apply _root_.OAI.VelocityDetection.PeriodicSpace.Jets.glue_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_smul _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_zero _root_.OAI.VelocityDetection.PeriodicSpace.Jets.norm_translate _root_.OAI.VelocityDetection.PeriodicSpace.Jets.restrict_ofPeriodicCurve _root_.OAI.VelocityDetection.PeriodicSpace.Jets.restrict_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_entry _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_zero _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofPeriodicCurve _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofSmoothPeriodic _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofValue _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_product _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_smul _root_.OAI.VelocityDetection.PeriodicSpace.Jets.wordPartial_cons _root_.OAI.VelocityDetection.PeriodicSpace.Jets.wordPartial_nil _root_.OAI.VelocityDetection.PeriodicSpace.cover_add _root_.OAI.VelocityDetection.PeriodicSpace.cover_sub _root_.OAI.VelocityDetection.PeriodicSpace.cover_zero _root_.OAI.VelocityDetection.PeriodicSpace.mul_apply _root_.OAI.VelocityDetection.PeriodicSpace.norm_realLift _root_.OAI.VelocityDetection.PeriodicSpace.norm_translate _root_.OAI.VelocityDetection.PeriodicSpace.realLift_add _root_.OAI.VelocityDetection.PeriodicSpace.realLift_apply _root_.OAI.VelocityDetection.PeriodicSpace.realLift_neg _root_.OAI.VelocityDetection.PeriodicSpace.realLift_ofPeriodic _root_.OAI.VelocityDetection.PeriodicSpace.realLift_smul _root_.OAI.VelocityDetection.PeriodicSpace.realLift_sub _root_.OAI.VelocityDetection.PeriodicSpace.realLift_zero _root_.OAI.VelocityDetection.PeriodicSpace.translate_add _root_.OAI.VelocityDetection.PeriodicSpace.translate_apply _root_.OAI.VelocityDetection.PeriodicSpace.translate_zero _root_.OAI.VelocityDetection.Periodization.lattice_add _root_.OAI.VelocityDetection.Periodization.lattice_zero _root_.OAI.VelocityDetection.RoutingArray.driftData_scalar _root_.OAI.VelocityDetection.SmoothProfiles.impulseData_scalar _root_.OAI.VelocityDetection.TailSpace.Jets.averageL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.average_zero_scale _root_.OAI.VelocityDetection.TailSpace.Jets.differentiateL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_average _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_entry _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_heat _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_translate _root_.OAI.VelocityDetection.TailSpace.Jets.entry_ofSmoothCompact _root_.OAI.VelocityDetection.TailSpace.Jets.evaluate_apply _root_.OAI.VelocityDetection.TailSpace.Jets.glue_value _root_.OAI.VelocityDetection.TailSpace.Jets.gradient_add _root_.OAI.VelocityDetection.TailSpace.Jets.gradient_smul _root_.OAI.VelocityDetection.TailSpace.Jets.gradient_zero _root_.OAI.VelocityDetection.TailSpace.Jets.heatExtension_of_nonneg _root_.OAI.VelocityDetection.TailSpace.Jets.heat_zero _root_.OAI.VelocityDetection.TailSpace.Jets.laplaceL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.laplace_heat _root_.OAI.VelocityDetection.TailSpace.Jets.norm_translate _root_.OAI.VelocityDetection.TailSpace.Jets.productL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.restrictL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_entry _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_product _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_restrict _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_value _root_.OAI.VelocityDetection.TailSpace.Jets.translate_add _root_.OAI.VelocityDetection.TailSpace.Jets.translate_entry _root_.OAI.VelocityDetection.TailSpace.Jets.translate_value _root_.OAI.VelocityDetection.TailSpace.Jets.translate_zero _root_.OAI.VelocityDetection.TailSpace.Jets.value_add _root_.OAI.VelocityDetection.TailSpace.Jets.value_ofSmoothCompact _root_.OAI.VelocityDetection.TailSpace.Jets.value_ofSupportedCurve _root_.OAI.VelocityDetection.TailSpace.Jets.value_ofValue _root_.OAI.VelocityDetection.TailSpace.Jets.value_product _root_.OAI.VelocityDetection.TailSpace.Jets.value_smul _root_.OAI.VelocityDetection.TailSpace.Jets.wordPartial_cons _root_.OAI.VelocityDetection.TailSpace.Jets.wordPartial_nil _root_.OAI.VelocityDetection.TailSpace.eval_apply _root_.OAI.VelocityDetection.TailSpace.mul_apply _root_.OAI.VelocityDetection.TailSpace.norm_translate _root_.OAI.VelocityDetection.TailSpace.ofCompact_apply _root_.OAI.VelocityDetection.TailSpace.toC0_apply _root_.OAI.VelocityDetection.TailSpace.toL1_apply _root_.OAI.VelocityDetection.TailSpace.translate_add _root_.OAI.VelocityDetection.TailSpace.translate_apply _root_.OAI.VelocityDetection.TailSpace.translate_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection.Cutoff
open scoped BigOperators Topology ContDiff
open Set Function Filter
open Filter
open scoped Topology ContDiff

theorem hasDerivAt_joinAt {f g fd gd : ℝ → ℝ} {c : ℝ}
    (hf : ∀ x, HasDerivAt f (fd x) x) (hg : ∀ x, HasDerivAt g (gd x) x)
    (hval : f c = g c) (hder : fd c = gd c) (x : ℝ) :
    HasDerivAt (joinAt c f g) (joinAt c fd gd x) x := by
  rcases lt_trichotomy x c with hxc | hxc | hcx
  · have he : joinAt c f g =ᶠ[𝓝 x] f := by
      filter_upwards [eventually_lt_nhds hxc] with y hy
      simp [joinAt, hy.le]
    simpa [joinAt, hxc.le] using (hf x).congr_of_eventuallyEq he
  · subst x
    have hl : HasDerivWithinAt (joinAt c f g) (fd c) (Iic c) c := by
      apply (hf c).hasDerivWithinAt.congr
      · intro y hy
        simp [joinAt, mem_Iic.mp hy]
      · simp [joinAt]
    have hr : HasDerivWithinAt (joinAt c f g) (fd c) (Ici c) c := by
      rw [hder]
      apply (hg c).hasDerivWithinAt.congr
      · intro y hy
        dsimp [joinAt]
        split_ifs with hyc
        · have : y = c := le_antisymm hyc hy
          subst y
          exact hval
        · rfl
      · simp [joinAt, hval]
    simpa [joinAt, Iic_union_Ici] using hl.union hr
  · have he : joinAt c f g =ᶠ[𝓝 x] g := by
      filter_upwards [eventually_gt_nhds hcx] with y hy
      simp [joinAt, not_le.mpr hy]
    simpa [joinAt, not_le.mpr hcx] using (hg x).congr_of_eventuallyEq he

theorem continuous_joinAt {f g : ℝ → ℝ} {c : ℝ} (hf : Continuous f)
    (hg : Continuous g) (hval : f c = g c) : Continuous (joinAt c f g) := by
  apply Continuous.if_le hf hg continuous_id continuous_const
  intro x hx
  change x = c at hx
  simpa only [hx] using hval

theorem hasDerivAt_polynomial (s : ℝ) : HasDerivAt polynomial (polynomialD s) s := by
  convert! (((hasDerivAt_id s).pow 3).const_mul 10 |>.sub
    (((hasDerivAt_id s).pow 4).const_mul 15)).add
    (((hasDerivAt_id s).pow 5).const_mul 6) using 1
  all_goals try with_reducible_and_instances rfl
  simp only [polynomialD, id_eq]
  ring

theorem hasDerivAt_polynomialD (s : ℝ) : HasDerivAt polynomialD (polynomialDD s) s := by
  convert! (((hasDerivAt_id s).pow 2).const_mul 30 |>.sub
    (((hasDerivAt_id s).pow 3).const_mul 60)).add
    (((hasDerivAt_id s).pow 4).const_mul 30) using 1
  all_goals try with_reducible_and_instances rfl
  simp only [polynomialDD, id_eq]
  ring

theorem hasDerivAt_step (s : ℝ) : HasDerivAt step (stepD s) s := by
  apply hasDerivAt_joinAt (fun x => hasDerivAt_const x 0)
    (hasDerivAt_joinAt hasDerivAt_polynomial (fun x => hasDerivAt_const x 1) ?_ ?_)
    <;> norm_num [joinAt, polynomial, polynomialD]

theorem hasDerivAt_stepD (s : ℝ) : HasDerivAt stepD (stepDD s) s := by
  apply hasDerivAt_joinAt (fun x => hasDerivAt_const x 0)
    (hasDerivAt_joinAt hasDerivAt_polynomialD (fun x => hasDerivAt_const x 0) ?_ ?_)
    <;> norm_num [joinAt, polynomialD, polynomialDD]

@[simp] theorem deriv_step : deriv step = stepD := funext (fun s => (hasDerivAt_step s).deriv)

@[simp] theorem deriv_stepD : deriv stepD = stepDD := funext (fun s => (hasDerivAt_stepD s).deriv)

theorem continuous_stepDD : Continuous stepDD := by
  apply continuous_joinAt continuous_const
    (continuous_joinAt (by unfold polynomialDD; fun_prop) continuous_const ?_)
    <;> norm_num [polynomialDD, joinAt]

theorem contDiff_step : ContDiff ℝ 2 step := by
  have hdiff : Differentiable ℝ step := fun x => (hasDerivAt_step x).differentiableAt
  have hdiffD : Differentiable ℝ stepD := fun x => (hasDerivAt_stepD x).differentiableAt
  have hD : ContDiff ℝ 1 stepD := by
    rw [contDiff_one_iff_deriv, deriv_stepD]
    exact ⟨hdiffD, continuous_stepDD⟩
  rw [show (2 : ℕ∞ω) = 1 + 1 by norm_num, contDiff_succ_iff_deriv, deriv_step]
  exact ⟨hdiff, by simp, hD⟩

theorem step_of_nonpos {s : ℝ} (hs : s ≤ 0) : step s = 0 := by
  simp [step, joinAt, hs]

theorem step_of_one_le {s : ℝ} (hs : 1 ≤ s) : step s = 1 := by
  have hn : ¬s ≤ 0 := by linarith
  dsimp [step, joinAt]
  rw [ite_eq_right hn]
  split_ifs with hs1
  · have : s = 1 := le_antisymm hs1 hs
    norm_num [this, polynomial]
  · rfl

theorem stepD_of_nonpos {s : ℝ} (hs : s ≤ 0) : stepD s = 0 := by
  simp [stepD, joinAt, hs]

theorem stepD_of_one_le {s : ℝ} (hs : 1 ≤ s) : stepD s = 0 := by
  have hn : ¬s ≤ 0 := by linarith
  dsimp [stepD, joinAt]
  rw [ite_eq_right hn]
  split_ifs with hs1
  · have : s = 1 := le_antisymm hs1 hs
    norm_num [this, polynomialD]
  · rfl

theorem stepDD_of_one_le {s : ℝ} (hs : 1 ≤ s) : stepDD s = 0 := by
  have hn : ¬s ≤ 0 := by linarith
  dsimp [stepDD, joinAt]
  rw [ite_eq_right hn]
  split_ifs with hs1
  · have : s = 1 := le_antisymm hs1 hs
    norm_num [this, polynomialDD]
  · rfl

theorem stepD_nonneg (s : ℝ) : 0 ≤ stepD s := by
  unfold stepD joinAt
  split_ifs
  · exact le_rfl
  · have heq : polynomialD s = 30 * s ^ 2 * (1 - s) ^ 2 := by
      unfold polynomialD
      ring
    rw [heq]
    positivity
  · exact le_rfl

theorem monotone_step : Monotone step := by
  apply monotone_of_deriv_nonneg (fun x => (hasDerivAt_step x).differentiableAt)
  simpa only [deriv_step] using stepD_nonneg

theorem step_mem_Icc (s : ℝ) : 0 ≤ step s ∧ step s ≤ 1 := by
  constructor
  · rcases le_total s 0 with hs | hs
    · rw [step_of_nonpos hs]
    · simpa only [step_of_nonpos (le_refl 0)] using monotone_step hs
  · rcases le_total 1 s with hs | hs
    · rw [step_of_one_le hs]
    · simpa only [step_of_one_le (le_refl 1)] using monotone_step hs

theorem polynomialDD_bound {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    |polynomialDD s| ≤ 360 := by
  have h2 : s ^ 2 ≤ 1 := pow_le_one₀ hs0 hs1
  have h3 : s ^ 3 ≤ 1 := pow_le_one₀ hs0 hs1
  calc
    |polynomialDD s| ≤ |60 * s - 180 * s ^ 2| + |120 * s ^ 3| := abs_add_le _ _
    _ ≤ |60 * s| + |180 * s ^ 2| + |120 * s ^ 3| := by
      have hb : |60 * s - 180 * s ^ 2| ≤ |60 * s| + |180 * s ^ 2| := by
        simpa only [Real.norm_eq_abs] using (norm_sub_le (60 * s) (180 * s ^ 2))
      linarith
    _ ≤ 360 := by
      rw [abs_of_nonneg (by positivity : 0 ≤ 60 * s),
        abs_of_nonneg (by positivity : 0 ≤ 180 * s ^ 2),
        abs_of_nonneg (by positivity : 0 ≤ 120 * s ^ 3)]
      linarith

theorem stepDD_bound (s : ℝ) : |stepDD s| ≤ 360 := by
  dsimp [stepDD, joinAt]
  split_ifs with hs0 hs1
  · norm_num
  · exact polynomialDD_bound (by linarith) hs1
  · norm_num

private theorem left_deriv (s : ℝ) : HasDerivAt (fun r : ℝ => 2 * (1 + r)) 2 s := by
  simpa using ((hasDerivAt_id s).const_add 1).const_mul 2

private theorem right_deriv (s : ℝ) : HasDerivAt (fun r : ℝ => 2 * (1 - r)) (-2) s := by
  simpa using ((hasDerivAt_const s 1).sub (hasDerivAt_id s)).const_mul 2

theorem hasDerivAt_profile (s : ℝ) : HasDerivAt profile (profileD s) s := by
  have hl := (hasDerivAt_step (2 * (1 + s))).comp s (left_deriv s)
  have hr := (hasDerivAt_step (2 * (1 - s))).comp s (right_deriv s)
  convert! hl.mul hr using 1
  all_goals try with_reducible_and_instances rfl
  dsimp [profileD]
  ring

theorem hasDerivAt_profileD (s : ℝ) : HasDerivAt profileD (profileDD s) s := by
  have hl := (hasDerivAt_step (2 * (1 + s))).comp s (left_deriv s)
  have hr := (hasDerivAt_step (2 * (1 - s))).comp s (right_deriv s)
  have hld := (hasDerivAt_stepD (2 * (1 + s))).comp s (left_deriv s)
  have hrd := (hasDerivAt_stepD (2 * (1 - s))).comp s (right_deriv s)
  convert! ((hld.const_mul 2).mul hr).sub ((hl.const_mul 2).mul hrd) using 1
  all_goals try with_reducible_and_instances rfl
  dsimp [profileDD]
  ring

@[simp] theorem deriv_profile : deriv profile = profileD :=
  funext (fun s => (hasDerivAt_profile s).deriv)

@[simp] theorem deriv_profileD : deriv profileD = profileDD :=
  funext (fun s => (hasDerivAt_profileD s).deriv)

theorem contDiff_profile : ContDiff ℝ 2 profile :=
  (contDiff_step.comp (by fun_prop)).mul (contDiff_step.comp (by fun_prop))

theorem profile_mem_Icc (s : ℝ) : 0 ≤ profile s ∧ profile s ≤ 1 := by
  have hl := step_mem_Icc (2 * (1 + s))
  have hr := step_mem_Icc (2 * (1 - s))
  refine ⟨mul_nonneg hl.1 hr.1, ?_⟩
  calc
    _ ≤ 1 * step (2 * (1 - s)) := mul_le_mul_of_nonneg_right hl.2 hr.1
    _ ≤ 1 := by simpa only [one_mul] using hr.2

theorem profile_one {s : ℝ} (hs : |s| ≤ 1 / 2) : profile s = 1 := by
  obtain ⟨hs0, hs1⟩ := abs_le.mp hs
  rw [profile, step_of_one_le (by linarith), step_of_one_le (by linarith), mul_one]

theorem profile_zero {s : ℝ} (hs : 1 ≤ |s|) : profile s = 0 := by
  rcases le_total s 0 with h | h
  · rw [abs_of_nonpos h] at hs
    rw [profile, step_of_nonpos (by linarith), zero_mul]
  · rw [abs_of_nonneg h] at hs
    rw [profile, step_of_nonpos (s := 2 * (1 - s)) (by linarith), mul_zero]

theorem profileDD_bound (s : ℝ) : |profileDD s| ≤ 1440 := by
  rcases le_total s 0 with hs | hs
  · have hr : 1 ≤ 2 * (1 - s) := by linarith
    simp only [profileDD, step_of_one_le hr, stepD_of_one_le hr,
      stepDD_of_one_le hr, mul_one, mul_zero, sub_zero, add_zero]
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    linarith [stepDD_bound (2 * (1 + s))]
  · have hl : 1 ≤ 2 * (1 + s) := by linarith
    simp only [profileDD, step_of_one_le hl, stepD_of_one_le hl,
      stepDD_of_one_le hl, mul_one, mul_zero, zero_mul, zero_sub, neg_zero, zero_add]
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    linarith [stepDD_bound (2 * (1 - s))]

theorem contDiff_cutoff (R : ℝ) : ContDiff ℝ 2 (cutoff R) :=
  (contDiff_profile.comp (by fun_prop)).mul (contDiff_profile.comp (by fun_prop))

theorem cutoff_mem_Icc (R : ℝ) (Y : Coord 2) : 0 ≤ cutoff R Y ∧ cutoff R Y ≤ 1 := by
  have hl := profile_mem_Icc (Y 0 / R)
  have hr := profile_mem_Icc (Y 1 / R)
  refine ⟨mul_nonneg hl.1 hr.1, ?_⟩
  calc
    _ ≤ 1 * profile (Y 1 / R) := mul_le_mul_of_nonneg_right hl.2 hr.1
    _ ≤ 1 := by simpa only [one_mul] using hr.2

theorem cutoff_one {R : ℝ} (hR : 0 < R) {Y : Coord 2}
    (hY : ∀ i, |Y i| ≤ R / 2) : cutoff R Y = 1 := by
  have hb (i : Fin 2) : |Y i / R| ≤ 1 / 2 := by
    rw [abs_div, abs_of_pos hR, div_le_iff₀ hR]
    linarith [hY i]
  simp only [cutoff, profile_one (hb 0), profile_one (hb 1), mul_one]

theorem cutoff_zero {R : ℝ} (hR : 0 < R) {Y : Coord 2}
    (hY : ∃ i, R ≤ |Y i|) : cutoff R Y = 0 := by
  obtain ⟨i, hi⟩ := hY
  have hb : 1 ≤ |Y i / R| := by
    rw [abs_div, abs_of_pos hR, le_div_iff₀ hR, one_mul]
    exact hi
  fin_cases i
  · change 1 ≤ |Y 0 / R| at hb
    simp only [cutoff, profile_zero hb, zero_mul]
  · change 1 ≤ |Y 1 / R| at hb
    simp only [cutoff, profile_zero hb, mul_zero]

theorem cutoff_one_on_support {R S : ℝ} (hR : 0 < R) (hRS : 2 * R ≤ S)
    {Y : Coord 2} (hY : cutoff R Y ≠ 0) : cutoff S Y = 1 := by
  apply cutoff_one (by linarith)
  intro i
  have hi : |Y i| < R := lt_of_not_ge (fun h => hY (cutoff_zero hR ⟨i, h⟩))
  linarith

theorem hasCompactSupport_cutoff {R : ℝ} (hR : 0 < R) : HasCompactSupport (cutoff R) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Coord 2) R)
  intro Y hY
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hR.le]
  intro i
  have hi : |Y i| < R := lt_of_not_ge (fun h => hY (cutoff_zero hR ⟨i, h⟩))
  simpa only [Real.norm_eq_abs] using hi.le

theorem spatialD_cutoff_zero (R : ℝ) :
    spatialD 0 (fun _ Y => cutoff R Y) =
      fun _ Y => (profileD (Y 0 / R) / R) * profile (Y 1 / R) := by
  funext t Y
  change deriv (fun s => profile (s / R) * profile (Y 1 / R)) (Y 0) = _
  have h := ((hasDerivAt_profile (Y 0 / R)).comp (Y 0)
    ((hasDerivAt_id (Y 0)).div_const R)).mul_const (profile (Y 1 / R))
  simpa only [Function.comp_def, id_eq, div_eq_mul_inv, one_mul] using h.deriv

theorem spatialD_cutoff_one (R : ℝ) :
    spatialD 1 (fun _ Y => cutoff R Y) =
      fun _ Y => profile (Y 0 / R) * (profileD (Y 1 / R) / R) := by
  funext t Y
  change deriv (fun s => profile (Y 0 / R) * profile (s / R)) (Y 1) = _
  have h := ((hasDerivAt_profile (Y 1 / R)).comp (Y 1)
    ((hasDerivAt_id (Y 1)).div_const R)).const_mul (profile (Y 0 / R))
  simpa only [Function.comp_def, id_eq, div_eq_mul_inv, one_mul] using h.deriv

theorem spatialD_cutoff_zero_zero (R : ℝ) :
    spatialD 0 (spatialD 0 (fun _ Y => cutoff R Y)) =
      fun _ Y => (profileDD (Y 0 / R) / R ^ 2) * profile (Y 1 / R) := by
  rw [spatialD_cutoff_zero]
  funext t Y
  change deriv (fun s => (profileD (s / R) / R) * profile (Y 1 / R)) (Y 0) = _
  have h := (((hasDerivAt_profileD (Y 0 / R)).comp (Y 0)
    ((hasDerivAt_id (Y 0)).div_const R)).div_const R).mul_const (profile (Y 1 / R))
  convert! h.deriv using 1
  all_goals try with_reducible_and_instances rfl
  simp only [div_eq_mul_inv]
  ring

theorem spatialD_cutoff_one_one (R : ℝ) :
    spatialD 1 (spatialD 1 (fun _ Y => cutoff R Y)) =
      fun _ Y => profile (Y 0 / R) * (profileDD (Y 1 / R) / R ^ 2) := by
  rw [spatialD_cutoff_one]
  funext t Y
  change deriv (fun s => profile (Y 0 / R) * (profileD (s / R) / R)) (Y 1) = _
  have h := (((hasDerivAt_profileD (Y 1 / R)).comp (Y 1)
    ((hasDerivAt_id (Y 1)).div_const R)).div_const R).const_mul (profile (Y 0 / R))
  convert! h.deriv using 1
  all_goals try with_reducible_and_instances rfl
  simp only [div_eq_mul_inv]
  ring

theorem laplacian_cutoff (R t : ℝ) (Y : Coord 2) :
    laplacian (fun _ X => cutoff R X) t Y =
      (profileDD (Y 0 / R) * profile (Y 1 / R) +
        profile (Y 0 / R) * profileDD (Y 1 / R)) / R ^ 2 := by
  simp only [laplacian, Fin.sum_univ_two,
    spatialD_cutoff_zero_zero, spatialD_cutoff_one_one]
  ring

private theorem profile_abs_le (s : ℝ) : |profile s| ≤ 1 := by
  rw [abs_of_nonneg (profile_mem_Icc s).1]
  exact (profile_mem_Icc s).2

theorem laplacian_cutoff_bound {R : ℝ} (hR : 0 < R) (t : ℝ) (Y : Coord 2) :
    |laplacian (fun _ X => cutoff R X) t Y| ≤ 2880 / R ^ 2 := by
  have hb0 : |profileDD (Y 0 / R) * profile (Y 1 / R)| ≤ 1440 := by
    rw [abs_mul]
    calc
      _ ≤ 1440 * 1 := mul_le_mul (profileDD_bound _) (profile_abs_le _) (abs_nonneg _) (by norm_num)
      _ = _ := by ring
  have hb1 : |profile (Y 0 / R) * profileDD (Y 1 / R)| ≤ 1440 := by
    rw [abs_mul]
    calc
      _ ≤ 1 * 1440 := mul_le_mul (profile_abs_le _) (profileDD_bound _) (abs_nonneg _) (by norm_num)
      _ = _ := by ring
  rw [laplacian_cutoff, abs_div, abs_of_pos (sq_pos_of_pos hR)]
  apply div_le_div_of_nonneg_right _ (sq_nonneg R)
  have htri := abs_add_le (profileDD (Y 0 / R) * profile (Y 1 / R))
    (profile (Y 0 / R) * profileDD (Y 1 / R))
  linarith

theorem laplacian_cutoff_bound_3000 {R : ℝ} (hR : 0 < R) (t : ℝ) (Y : Coord 2) :
    |laplacian (fun _ X => cutoff R X) t Y| ≤ 3000 / R ^ 2 := by
  exact (laplacian_cutoff_bound hR t Y).trans
    (div_le_div_of_nonneg_right (by norm_num) (sq_nonneg R))

theorem continuous_profileDD : Continuous profileDD := by
  have hP := contDiff_step.continuous
  have hD : Continuous stepD :=
    (show Differentiable ℝ stepD from fun s => (hasDerivAt_stepD s).differentiableAt).continuous
  have hDD := continuous_stepDD
  unfold profileDD
  fun_prop

theorem continuous_laplacian_cutoff (R t : ℝ) :
    Continuous (laplacian (fun _ X => cutoff R X) t) := by
  have hP := contDiff_profile.continuous
  have hDD := continuous_profileDD
  change Continuous fun Y => laplacian (fun _ X => cutoff R X) t Y
  simp_rw [laplacian_cutoff]
  fun_prop

theorem profileD_zero {s : ℝ} (hs : 1 ≤ |s|) : profileD s = 0 := by
  rcases le_total s 0 with h | h
  · rw [abs_of_nonpos h] at hs
    simp only [profileD, step_of_nonpos (by linarith : 2 * (1 + s) ≤ 0),
      stepD_of_nonpos (by linarith : 2 * (1 + s) ≤ 0), mul_zero, zero_mul, sub_zero]
  · rw [abs_of_nonneg h] at hs
    simp only [profileD, step_of_nonpos (by linarith : 2 * (1 - s) ≤ 0),
      stepD_of_nonpos (by linarith : 2 * (1 - s) ≤ 0), mul_zero, sub_zero]

end VelocityDetection.Cutoff
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_CutoffObservation
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection.CutoffObservation
open scoped BigOperators Topology ContDiff
open Set Function Filter
open MeasureTheory
variable {α : Type*} [MeasurableSpace α] {μ : Measure α}
  {ρ φ ψ : α → ℝ} {s : Set α}

theorem integrable_capture (hρ : Integrable ρ μ)
    (hφ : AEStronglyMeasurable φ μ) (hφ0 : ∀ x, 0 ≤ φ x) (hφ1 : ∀ x, φ x ≤ 1) :
    Integrable (fun x => φ x * ρ x) μ := by
  apply hρ.bdd_mul hφ
  exact Filter.Eventually.of_forall (fun x => by simpa [Real.norm_eq_abs, abs_of_nonneg (hφ0 x)] using hφ1 x)

theorem capture_le_setIntegral (hs : MeasurableSet s) (hρ : Integrable ρ μ)
    (hρ0 : ∀ x, 0 ≤ ρ x) (hφ : AEStronglyMeasurable φ μ)
    (hφ0 : ∀ x, 0 ≤ φ x) (hφ1 : ∀ x, φ x ≤ 1)
    (hoff : ∀ x, x ∉ s → φ x = 0) :
    (∫ x, φ x * ρ x ∂μ) ≤ ∫ x in s, ρ x ∂μ := by
  rw [← integral_indicator hs]
  apply integral_mono (integrable_capture hρ hφ hφ0 hφ1) (hρ.indicator hs)
  intro x
  by_cases hx : x ∈ s
  · simp only [Set.indicator_of_mem hx]
    exact mul_le_of_le_one_left (hρ0 x) (hφ1 x)
  · simp [hx, hoff x hx]

theorem setIntegral_le_total_sub_capture (hs : MeasurableSet s) (hρ : Integrable ρ μ)
    (hρ0 : ∀ x, 0 ≤ ρ x) (hφ : AEStronglyMeasurable φ μ)
    (hφ0 : ∀ x, 0 ≤ φ x) (hφ1 : ∀ x, φ x ≤ 1)
    (hon : ∀ x, x ∈ s → φ x = 0) :
    (∫ x in s, ρ x ∂μ) ≤ (∫ x, ρ x ∂μ) - ∫ x, φ x * ρ x ∂μ := by
  have hi := integrable_capture hρ hφ hφ0 hφ1
  rw [← integral_sub hρ hi, ← integral_indicator hs]
  apply integral_mono (hρ.indicator hs) (hρ.sub hi)
  intro x
  by_cases hx : x ∈ s
  · simp [hx, hon x hx]
  · simp only [Set.indicator_of_notMem hx]
    exact sub_nonneg.mpr (mul_le_of_le_one_left (hρ0 x) (hφ1 x))

theorem capture_monotone_at_change (hρ : Integrable ρ μ) (hρ0 : ∀ x, 0 ≤ ρ x)
    (hφ : AEStronglyMeasurable φ μ) (hφ0 : ∀ x, 0 ≤ φ x) (hφ1 : ∀ x, φ x ≤ 1)
    (hψ : AEStronglyMeasurable ψ μ) (hψ0 : ∀ x, 0 ≤ ψ x) (hψ1 : ∀ x, ψ x ≤ 1)
    (hchange : ∀ x, φ x ≠ 0 → ψ x = 1) :
    (∫ x, φ x * ρ x ∂μ) ≤ ∫ x, ψ x * ρ x ∂μ := by
  apply integral_mono (integrable_capture hρ hφ hφ0 hφ1)
    (integrable_capture hρ hψ hψ0 hψ1)
  intro x
  apply mul_le_mul_of_nonneg_right _ (hρ0 x)
  by_cases hx : φ x = 0
  · simpa only [hx] using hψ0 x
  · simpa only [hchange x hx] using hφ1 x

theorem positive_margin (hs : MeasurableSet s) (hρ : Integrable ρ μ)
    (hρ0 : ∀ x, 0 ≤ ρ x) (hφ : AEStronglyMeasurable φ μ)
    (hφ0 : ∀ x, 0 ≤ φ x) (hφ1 : ∀ x, φ x ≤ 1)
    (hoff : ∀ x, x ∉ s → φ x = 0) (hmass : ∫ x, ρ x ∂μ = 1)
    {δ : ℝ} (hδ : δ < 1 / 24) (hretained : (∫ x, ρ x ∂μ) - δ ≤ ∫ x, φ x * ρ x ∂μ) :
    (3 / 4 : ℝ) < ∫ x in s, ρ x ∂μ := by
  have h := capture_le_setIntegral hs hρ hρ0 hφ hφ0 hφ1 hoff
  rw [hmass] at hretained
  linarith

theorem negative_margin (hs : MeasurableSet s) (hρ : Integrable ρ μ)
    (hρ0 : ∀ x, 0 ≤ ρ x) (hφ : AEStronglyMeasurable φ μ)
    (hφ0 : ∀ x, 0 ≤ φ x) (hφ1 : ∀ x, φ x ≤ 1)
    (hon : ∀ x, x ∈ s → φ x = 0)
    {δ : ℝ} (hδ : δ < 1 / 24) (hretained : (∫ x, ρ x ∂μ) - δ ≤ ∫ x, φ x * ρ x ∂μ) :
    (∫ x in s, ρ x ∂μ) < (1 / 4 : ℝ) := by
  have h := setIntegral_le_total_sub_capture hs hρ hρ0 hφ hφ0 hφ1 hon
  linarith

end VelocityDetection.CutoffObservation
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_Observation
attribute [-instance] _root_.OAI.VelocityDetection.TailSpace.Jets.instCompleteSpaceSubtypeDataMemSubmoduleRealCompatibleJets _root_.OAI.VelocityDetection.TailSpace.Jets.instNormedAddCommGroupSubtypeDataMemSubmoduleRealCompatibleJets _root_.OAI.VelocityDetection.TailSpace.Jets.instNormedSpaceRealSubtypeDataMemSubmoduleCompatibleJets _root_.OAI.VelocityDetection.TailSpace.instCompleteSpaceSubtypeProdZeroAtInftyContinuousMapCoordRealAEEqFunVolumeMemAddSubgroupLpOfNatENNRealSubmoduleCompatible
attribute [-simp] _root_.OAI.VelocityDetection.Cylinder.join_split _root_.OAI.VelocityDetection.HeatKernels.integral_kernel _root_.OAI.VelocityDetection.HeatKernels.integral_normal _root_.OAI.VelocityDetection.HeatKernels.normal_two_neg _root_.OAI.VelocityDetection.JointCalculus.horizontalLinear_apply _root_.OAI.VelocityDetection.JointCalculus.projection_apply _root_.OAI.VelocityDetection.MildScalar.SupportedData.curve_apply _root_.OAI.VelocityDetection.MildScalar.SupportedData.jets_value _root_.OAI.VelocityDetection.MildScalar.driftKernel_apply _root_.OAI.VelocityDetection.MildScalar.extend_lowerCurve _root_.OAI.VelocityDetection.MildScalar.lowerCurve_apply _root_.OAI.VelocityDetection.MildScalar.shortCurve_apply _root_.OAI.VelocityDetection.MildScalar.valueTailL_apply _root_.OAI.VelocityDetection.PeriodicMild.PeriodicData.jets_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.averageL_apply _root_.OAI.VelocityDetection.PeriodicSpace.Jets.average_zero_scale _root_.OAI.VelocityDetection.PeriodicSpace.Jets.differentiate_average _root_.OAI.VelocityDetection.PeriodicSpace.Jets.differentiate_translate _root_.OAI.VelocityDetection.PeriodicSpace.Jets.evaluate_apply _root_.OAI.VelocityDetection.PeriodicSpace.Jets.glue_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_smul _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_zero _root_.OAI.VelocityDetection.PeriodicSpace.Jets.norm_translate _root_.OAI.VelocityDetection.PeriodicSpace.Jets.restrict_ofPeriodicCurve _root_.OAI.VelocityDetection.PeriodicSpace.Jets.restrict_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_entry _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_zero _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofPeriodicCurve _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofSmoothPeriodic _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofValue _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_product _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_smul _root_.OAI.VelocityDetection.PeriodicSpace.Jets.wordPartial_cons _root_.OAI.VelocityDetection.PeriodicSpace.Jets.wordPartial_nil _root_.OAI.VelocityDetection.PeriodicSpace.cover_add _root_.OAI.VelocityDetection.PeriodicSpace.cover_sub _root_.OAI.VelocityDetection.PeriodicSpace.cover_zero _root_.OAI.VelocityDetection.PeriodicSpace.mul_apply _root_.OAI.VelocityDetection.PeriodicSpace.norm_realLift _root_.OAI.VelocityDetection.PeriodicSpace.norm_translate _root_.OAI.VelocityDetection.PeriodicSpace.realLift_add _root_.OAI.VelocityDetection.PeriodicSpace.realLift_apply _root_.OAI.VelocityDetection.PeriodicSpace.realLift_neg _root_.OAI.VelocityDetection.PeriodicSpace.realLift_ofPeriodic _root_.OAI.VelocityDetection.PeriodicSpace.realLift_smul _root_.OAI.VelocityDetection.PeriodicSpace.realLift_sub _root_.OAI.VelocityDetection.PeriodicSpace.realLift_zero _root_.OAI.VelocityDetection.PeriodicSpace.translate_add _root_.OAI.VelocityDetection.PeriodicSpace.translate_apply _root_.OAI.VelocityDetection.PeriodicSpace.translate_zero _root_.OAI.VelocityDetection.Periodization.lattice_add _root_.OAI.VelocityDetection.Periodization.lattice_zero _root_.OAI.VelocityDetection.RoutingArray.driftData_scalar _root_.OAI.VelocityDetection.SmoothProfiles.impulseData_scalar _root_.OAI.VelocityDetection.TailSpace.Jets.averageL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.average_zero_scale _root_.OAI.VelocityDetection.TailSpace.Jets.differentiateL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_average _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_entry _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_heat _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_translate _root_.OAI.VelocityDetection.TailSpace.Jets.entry_ofSmoothCompact _root_.OAI.VelocityDetection.TailSpace.Jets.evaluate_apply _root_.OAI.VelocityDetection.TailSpace.Jets.glue_value _root_.OAI.VelocityDetection.TailSpace.Jets.gradient_add _root_.OAI.VelocityDetection.TailSpace.Jets.gradient_smul _root_.OAI.VelocityDetection.TailSpace.Jets.gradient_zero _root_.OAI.VelocityDetection.TailSpace.Jets.heatExtension_of_nonneg _root_.OAI.VelocityDetection.TailSpace.Jets.heat_zero _root_.OAI.VelocityDetection.TailSpace.Jets.laplaceL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.laplace_heat _root_.OAI.VelocityDetection.TailSpace.Jets.norm_translate _root_.OAI.VelocityDetection.TailSpace.Jets.productL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.restrictL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_entry _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_product _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_restrict _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_value _root_.OAI.VelocityDetection.TailSpace.Jets.translate_add _root_.OAI.VelocityDetection.TailSpace.Jets.translate_entry _root_.OAI.VelocityDetection.TailSpace.Jets.translate_value _root_.OAI.VelocityDetection.TailSpace.Jets.translate_zero _root_.OAI.VelocityDetection.TailSpace.Jets.value_add _root_.OAI.VelocityDetection.TailSpace.Jets.value_ofSmoothCompact _root_.OAI.VelocityDetection.TailSpace.Jets.value_ofSupportedCurve _root_.OAI.VelocityDetection.TailSpace.Jets.value_ofValue _root_.OAI.VelocityDetection.TailSpace.Jets.value_product _root_.OAI.VelocityDetection.TailSpace.Jets.value_smul _root_.OAI.VelocityDetection.TailSpace.Jets.wordPartial_cons _root_.OAI.VelocityDetection.TailSpace.Jets.wordPartial_nil _root_.OAI.VelocityDetection.TailSpace.eval_apply _root_.OAI.VelocityDetection.TailSpace.mul_apply _root_.OAI.VelocityDetection.TailSpace.norm_translate _root_.OAI.VelocityDetection.TailSpace.ofCompact_apply _root_.OAI.VelocityDetection.TailSpace.toC0_apply _root_.OAI.VelocityDetection.TailSpace.toL1_apply _root_.OAI.VelocityDetection.TailSpace.translate_add _root_.OAI.VelocityDetection.TailSpace.translate_apply _root_.OAI.VelocityDetection.TailSpace.translate_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection.Observation
open scoped BigOperators Topology ContDiff
open Set Function Filter
open MeasureTheory

theorem normalized_vertical_period (ρ : Coord 2 → ℝ) :
    (∫ q in upperHalfPlane ×ˢ Ioc (0 : ℝ) 1, ρ q.1 ∂(volume.prod volume)) =
      ∫ X in upperHalfPlane, ρ X := by
  have h := setIntegral_prod_mul (μ := (volume : Measure (Coord 2)))
    (ν := (volume : Measure ℝ)) ρ (fun _ : ℝ => (1 : ℝ)) upperHalfPlane (Ioc (0 : ℝ) 1)
  simpa using h

@[simp] theorem planeMass_lift (a : VectorField 2) (w : ScalarField 2) (t : ℝ) :
    planeMass (liftVelocity a w) t = ∫ X in upperHalfPlane, w t X := by
  simp only [planeMass, liftVelocity, Matrix.cons_val, horizontal_join]
  exact normalized_vertical_period (w t)

theorem planeEvent_lift (a : VectorField 2) (w : ScalarField 2) :
    planeEvent (liftVelocity a w) ↔
      ∃ t : ℝ, 0 ≤ t ∧ (1 / 2 : ℝ) < ∫ X in upperHalfPlane, w t X := by
  simp only [planeEvent, planeMass_lift, Nat.cast_ofNat]

end VelocityDetection.Observation
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_CutoffCutoffZeroOnUpper
attribute [-instance] _root_.OAI.VelocityDetection.TailSpace.Jets.instCompleteSpaceSubtypeDataMemSubmoduleRealCompatibleJets _root_.OAI.VelocityDetection.TailSpace.Jets.instNormedAddCommGroupSubtypeDataMemSubmoduleRealCompatibleJets _root_.OAI.VelocityDetection.TailSpace.Jets.instNormedSpaceRealSubtypeDataMemSubmoduleCompatibleJets _root_.OAI.VelocityDetection.TailSpace.instCompleteSpaceSubtypeProdZeroAtInftyContinuousMapCoordRealAEEqFunVolumeMemAddSubgroupLpOfNatENNRealSubmoduleCompatible
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection.Cutoff
open scoped BigOperators Topology ContDiff
open Set Function Filter
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ContDiff
open scoped Topology ContDiff BigOperators

theorem cutoff_zero_on_upper {R : ℝ} (hR : 0 < R) {c : Coord 2}
    (hc : c 1 ≤ -R) {X : Coord 2} (hX : X ∈ Observation.upperHalfPlane) :
    cutoff R (X - c) = 0 := by
  apply cutoff_zero hR
  refine ⟨1, ?_⟩
  change R ≤ |X 1 - c 1|
  have hX' : 0 < X 1 := hX
  exact le_trans (by linarith) (le_abs_self _)

theorem cutoff_zero_off_upper {R : ℝ} (hR : 0 < R) {c : Coord 2}
    (hc : R ≤ c 1) {X : Coord 2} (hX : X ∉ Observation.upperHalfPlane) :
    cutoff R (X - c) = 0 := by
  apply cutoff_zero hR
  refine ⟨1, ?_⟩
  change R ≤ |X 1 - c 1|
  have hX' : X 1 ≤ 0 := not_lt.mp hX
  exact le_trans (by linarith) (neg_le_abs _)

theorem upper_mass_small {R δ : ℝ} (hR : 0 < R) {c : Coord 2}
    {ρ : Coord 2 → ℝ} (hρ : Integrable ρ) (hρ0 : ∀ X, 0 ≤ ρ X)
    (hc : c 1 ≤ -R) (hδ : δ < 1 / 24)
    (hretained : (∫ X, ρ X) - (∫ X, cutoff R (X - c) * ρ X) ≤ δ) :
    (∫ X in Observation.upperHalfPlane, ρ X) < (1 / 4 : ℝ) := by
  apply CutoffObservation.negative_margin
    (isOpen_lt continuous_const (continuous_apply 1) |>.measurableSet) hρ hρ0
    ((contDiff_cutoff R).continuous.comp (continuous_id.sub continuous_const)).aestronglyMeasurable
    (fun X => (cutoff_mem_Icc R (X - c)).1) (fun X => (cutoff_mem_Icc R (X - c)).2)
    (fun X hX => cutoff_zero_on_upper hR hc hX) hδ
  change (∫ X, ρ X) - δ ≤ ∫ X, cutoff R (X - c) * ρ X
  linarith

theorem upper_mass_large {R δ : ℝ} (hR : 0 < R) {c : Coord 2}
    {ρ : Coord 2 → ℝ} (hρ : Integrable ρ) (hρ0 : ∀ X, 0 ≤ ρ X)
    (hc : R ≤ c 1) (hδ : δ < 1 / 24) (hmass : (∫ X, ρ X) = 1)
    (hretained : (∫ X, ρ X) - (∫ X, cutoff R (X - c) * ρ X) ≤ δ) :
    (3 / 4 : ℝ) < ∫ X in Observation.upperHalfPlane, ρ X := by
  apply CutoffObservation.positive_margin
    (isOpen_lt continuous_const (continuous_apply 1) |>.measurableSet) hρ hρ0
    ((contDiff_cutoff R).continuous.comp (continuous_id.sub continuous_const)).aestronglyMeasurable
    (fun X => (cutoff_mem_Icc R (X - c)).1) (fun X => (cutoff_mem_Icc R (X - c)).2)
    (fun X hX => cutoff_zero_off_upper hR hc hX) hmass hδ
  change (∫ X, ρ X) - δ ≤ ∫ X, cutoff R (X - c) * ρ X
  linarith

end VelocityDetection.Cutoff
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_CutoffDecay
attribute [-instance] _root_.OAI.VelocityDetection.TailSpace.Jets.instCompleteSpaceSubtypeDataMemSubmoduleRealCompatibleJets _root_.OAI.VelocityDetection.TailSpace.Jets.instNormedAddCommGroupSubtypeDataMemSubmoduleRealCompatibleJets _root_.OAI.VelocityDetection.TailSpace.Jets.instNormedSpaceRealSubtypeDataMemSubmoduleCompatibleJets _root_.OAI.VelocityDetection.TailSpace.instCompleteSpaceSubtypeProdZeroAtInftyContinuousMapCoordRealAEEqFunVolumeMemAddSubgroupLpOfNatENNRealSubmoduleCompatible
attribute [-simp] _root_.OAI.VelocityDetection.Cylinder.join_split _root_.OAI.VelocityDetection.HeatKernels.integral_kernel _root_.OAI.VelocityDetection.HeatKernels.integral_normal _root_.OAI.VelocityDetection.HeatKernels.normal_two_neg _root_.OAI.VelocityDetection.JointCalculus.horizontalLinear_apply _root_.OAI.VelocityDetection.JointCalculus.projection_apply _root_.OAI.VelocityDetection.MildScalar.SupportedData.curve_apply _root_.OAI.VelocityDetection.MildScalar.SupportedData.jets_value _root_.OAI.VelocityDetection.MildScalar.driftKernel_apply _root_.OAI.VelocityDetection.MildScalar.extend_lowerCurve _root_.OAI.VelocityDetection.MildScalar.lowerCurve_apply _root_.OAI.VelocityDetection.MildScalar.shortCurve_apply _root_.OAI.VelocityDetection.MildScalar.valueTailL_apply _root_.OAI.VelocityDetection.Observation.horizontal_join _root_.OAI.VelocityDetection.Observation.planeMass_lift _root_.OAI.VelocityDetection.PeriodicMild.PeriodicData.jets_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.averageL_apply _root_.OAI.VelocityDetection.PeriodicSpace.Jets.average_zero_scale _root_.OAI.VelocityDetection.PeriodicSpace.Jets.differentiate_average _root_.OAI.VelocityDetection.PeriodicSpace.Jets.differentiate_translate _root_.OAI.VelocityDetection.PeriodicSpace.Jets.evaluate_apply _root_.OAI.VelocityDetection.PeriodicSpace.Jets.glue_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_smul _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_zero _root_.OAI.VelocityDetection.PeriodicSpace.Jets.norm_translate _root_.OAI.VelocityDetection.PeriodicSpace.Jets.restrict_ofPeriodicCurve _root_.OAI.VelocityDetection.PeriodicSpace.Jets.restrict_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_entry _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_zero _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofPeriodicCurve _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofSmoothPeriodic _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofValue _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_product _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_smul _root_.OAI.VelocityDetection.PeriodicSpace.Jets.wordPartial_cons _root_.OAI.VelocityDetection.PeriodicSpace.Jets.wordPartial_nil _root_.OAI.VelocityDetection.PeriodicSpace.cover_add _root_.OAI.VelocityDetection.PeriodicSpace.cover_sub _root_.OAI.VelocityDetection.PeriodicSpace.cover_zero _root_.OAI.VelocityDetection.PeriodicSpace.mul_apply _root_.OAI.VelocityDetection.PeriodicSpace.norm_realLift _root_.OAI.VelocityDetection.PeriodicSpace.norm_translate _root_.OAI.VelocityDetection.PeriodicSpace.realLift_add _root_.OAI.VelocityDetection.PeriodicSpace.realLift_apply _root_.OAI.VelocityDetection.PeriodicSpace.realLift_neg _root_.OAI.VelocityDetection.PeriodicSpace.realLift_ofPeriodic _root_.OAI.VelocityDetection.PeriodicSpace.realLift_smul _root_.OAI.VelocityDetection.PeriodicSpace.realLift_sub _root_.OAI.VelocityDetection.PeriodicSpace.realLift_zero _root_.OAI.VelocityDetection.PeriodicSpace.translate_add _root_.OAI.VelocityDetection.PeriodicSpace.translate_apply _root_.OAI.VelocityDetection.PeriodicSpace.translate_zero _root_.OAI.VelocityDetection.Periodization.lattice_add _root_.OAI.VelocityDetection.Periodization.lattice_zero _root_.OAI.VelocityDetection.RoutingArray.driftData_scalar _root_.OAI.VelocityDetection.SmoothProfiles.impulseData_scalar _root_.OAI.VelocityDetection.TailSpace.Jets.averageL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.average_zero_scale _root_.OAI.VelocityDetection.TailSpace.Jets.differentiateL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_average _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_entry _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_heat _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_translate _root_.OAI.VelocityDetection.TailSpace.Jets.entry_ofSmoothCompact _root_.OAI.VelocityDetection.TailSpace.Jets.evaluate_apply _root_.OAI.VelocityDetection.TailSpace.Jets.glue_value _root_.OAI.VelocityDetection.TailSpace.Jets.gradient_add _root_.OAI.VelocityDetection.TailSpace.Jets.gradient_smul _root_.OAI.VelocityDetection.TailSpace.Jets.gradient_zero _root_.OAI.VelocityDetection.TailSpace.Jets.heatExtension_of_nonneg _root_.OAI.VelocityDetection.TailSpace.Jets.heat_zero _root_.OAI.VelocityDetection.TailSpace.Jets.laplaceL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.laplace_heat _root_.OAI.VelocityDetection.TailSpace.Jets.norm_translate _root_.OAI.VelocityDetection.TailSpace.Jets.productL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.restrictL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_entry _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_product _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_restrict _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_value _root_.OAI.VelocityDetection.TailSpace.Jets.translate_add _root_.OAI.VelocityDetection.TailSpace.Jets.translate_entry _root_.OAI.VelocityDetection.TailSpace.Jets.translate_value _root_.OAI.VelocityDetection.TailSpace.Jets.translate_zero _root_.OAI.VelocityDetection.TailSpace.Jets.value_add _root_.OAI.VelocityDetection.TailSpace.Jets.value_ofSmoothCompact _root_.OAI.VelocityDetection.TailSpace.Jets.value_ofSupportedCurve _root_.OAI.VelocityDetection.TailSpace.Jets.value_ofValue _root_.OAI.VelocityDetection.TailSpace.Jets.value_product _root_.OAI.VelocityDetection.TailSpace.Jets.value_smul _root_.OAI.VelocityDetection.TailSpace.Jets.wordPartial_cons _root_.OAI.VelocityDetection.TailSpace.Jets.wordPartial_nil _root_.OAI.VelocityDetection.TailSpace.eval_apply _root_.OAI.VelocityDetection.TailSpace.mul_apply _root_.OAI.VelocityDetection.TailSpace.norm_translate _root_.OAI.VelocityDetection.TailSpace.ofCompact_apply _root_.OAI.VelocityDetection.TailSpace.toC0_apply _root_.OAI.VelocityDetection.TailSpace.toL1_apply _root_.OAI.VelocityDetection.TailSpace.translate_add _root_.OAI.VelocityDetection.TailSpace.translate_apply _root_.OAI.VelocityDetection.TailSpace.translate_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection.Cutoff
open scoped BigOperators Topology ContDiff
open Set Function Filter
open Filter
open scoped Topology ContDiff

theorem spatialD_cutoff_zero_of_large {R : ℝ} (hR : 0 < R) {Y : Coord 2}
    (hY : ∃ j, R ≤ |Y j|) (i : Fin 2) (t : ℝ) :
    spatialD i (fun _ X => cutoff R X) t Y = 0 := by
  obtain ⟨j, hj⟩ := hY
  have hb : 1 ≤ |Y j / R| := by
    rw [abs_div, abs_of_pos hR, le_div_iff₀ hR, one_mul]
    exact hj
  fin_cases i <;> fin_cases j
  · change 1 ≤ |Y 0 / R| at hb
    change spatialD 0 (fun _ X => cutoff R X) t Y = 0
    simp only [spatialD_cutoff_zero, profileD_zero hb, zero_div, zero_mul]
  · change 1 ≤ |Y 1 / R| at hb
    change spatialD 0 (fun _ X => cutoff R X) t Y = 0
    simp only [spatialD_cutoff_zero, profile_zero hb, mul_zero]
  · change 1 ≤ |Y 0 / R| at hb
    change spatialD 1 (fun _ X => cutoff R X) t Y = 0
    simp only [spatialD_cutoff_one, profile_zero hb, zero_mul]
  · change 1 ≤ |Y 1 / R| at hb
    change spatialD 1 (fun _ X => cutoff R X) t Y = 0
    simp only [spatialD_cutoff_one, profileD_zero hb, zero_div, mul_zero]

end VelocityDetection.Cutoff
end

noncomputable section
namespace VelocityDetection.Cutoff
open scoped BigOperators Topology ContDiff
open Set Function Filter
open Filter
open scoped Topology ContDiff
open MeasureTheory

theorem integral_laplacian_mul_lower {R ν : ℝ} (hR : 0 < R) (hν : 0 ≤ ν)
    (c : Coord 2) {ρ : Coord 2 → ℝ} (hρ : Integrable ρ) (hρ0 : ∀ X, 0 ≤ ρ X)
    (hmass : (∫ X, ρ X) ≤ 1) :
    -(ν * 3000 / R ^ 2) ≤
      ν * ∫ X, laplacian (fun _ Y => cutoff R Y) 0 (X - c) * ρ X := by
  let B : ℝ := 3000 / R ^ 2
  have hB : 0 ≤ B := by dsimp [B] <;> positivity
  have hf : Continuous (fun X => laplacian (fun _ Y => cutoff R Y) 0 (X - c)) :=
    (continuous_laplacian_cutoff R 0).comp (continuous_id.sub continuous_const)
  have hint : Integrable (fun X => laplacian (fun _ Y => cutoff R Y) 0 (X - c) * ρ X) :=
    hρ.bdd_mul hf.aestronglyMeasurable (Filter.Eventually.of_forall (fun X =>
      by simpa only [Real.norm_eq_abs] using laplacian_cutoff_bound_3000 hR 0 (X - c)))
  have hi : (∫ X, (-B) * ρ X) ≤
      ∫ X, laplacian (fun _ Y => cutoff R Y) 0 (X - c) * ρ X := by
    apply integral_mono (hρ.const_mul _) hint
    intro X
    exact mul_le_mul_of_nonneg_right (abs_le.mp (laplacian_cutoff_bound_3000 hR 0 (X - c))).1 (hρ0 X)
  rw [integral_const_mul] at hi
  have hm : -B ≤ (-B) * ∫ X, ρ X := by nlinarith
  have hle := mul_le_mul_of_nonneg_left (hm.trans hi) hν
  calc
    -(ν * 3000 / R ^ 2) = ν * -B := by dsimp [B] <;> ring
    _ ≤ _ := hle

end VelocityDetection.Cutoff
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_MovingCutoff
attribute [-instance] _root_.OAI.VelocityDetection.TailSpace.Jets.instCompleteSpaceSubtypeDataMemSubmoduleRealCompatibleJets _root_.OAI.VelocityDetection.TailSpace.Jets.instNormedAddCommGroupSubtypeDataMemSubmoduleRealCompatibleJets _root_.OAI.VelocityDetection.TailSpace.Jets.instNormedSpaceRealSubtypeDataMemSubmoduleCompatibleJets _root_.OAI.VelocityDetection.TailSpace.instCompleteSpaceSubtypeProdZeroAtInftyContinuousMapCoordRealAEEqFunVolumeMemAddSubgroupLpOfNatENNRealSubmoduleCompatible
attribute [-simp] _root_.OAI.VelocityDetection.Cylinder.join_split _root_.OAI.VelocityDetection.HeatKernels.integral_kernel _root_.OAI.VelocityDetection.HeatKernels.integral_normal _root_.OAI.VelocityDetection.HeatKernels.normal_two_neg _root_.OAI.VelocityDetection.JointCalculus.horizontalLinear_apply _root_.OAI.VelocityDetection.JointCalculus.projection_apply _root_.OAI.VelocityDetection.MildScalar.SupportedData.curve_apply _root_.OAI.VelocityDetection.MildScalar.SupportedData.jets_value _root_.OAI.VelocityDetection.MildScalar.driftKernel_apply _root_.OAI.VelocityDetection.MildScalar.extend_lowerCurve _root_.OAI.VelocityDetection.MildScalar.lowerCurve_apply _root_.OAI.VelocityDetection.MildScalar.shortCurve_apply _root_.OAI.VelocityDetection.MildScalar.valueTailL_apply _root_.OAI.VelocityDetection.Observation.horizontal_join _root_.OAI.VelocityDetection.Observation.planeMass_lift _root_.OAI.VelocityDetection.PeriodicMild.PeriodicData.jets_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.averageL_apply _root_.OAI.VelocityDetection.PeriodicSpace.Jets.average_zero_scale _root_.OAI.VelocityDetection.PeriodicSpace.Jets.differentiate_average _root_.OAI.VelocityDetection.PeriodicSpace.Jets.differentiate_translate _root_.OAI.VelocityDetection.PeriodicSpace.Jets.evaluate_apply _root_.OAI.VelocityDetection.PeriodicSpace.Jets.glue_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_smul _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_zero _root_.OAI.VelocityDetection.PeriodicSpace.Jets.norm_translate _root_.OAI.VelocityDetection.PeriodicSpace.Jets.restrict_ofPeriodicCurve _root_.OAI.VelocityDetection.PeriodicSpace.Jets.restrict_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_entry _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_zero _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofPeriodicCurve _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofSmoothPeriodic _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofValue _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_product _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_smul _root_.OAI.VelocityDetection.PeriodicSpace.Jets.wordPartial_cons _root_.OAI.VelocityDetection.PeriodicSpace.Jets.wordPartial_nil _root_.OAI.VelocityDetection.PeriodicSpace.cover_add _root_.OAI.VelocityDetection.PeriodicSpace.cover_sub _root_.OAI.VelocityDetection.PeriodicSpace.cover_zero _root_.OAI.VelocityDetection.PeriodicSpace.mul_apply _root_.OAI.VelocityDetection.PeriodicSpace.norm_realLift _root_.OAI.VelocityDetection.PeriodicSpace.norm_translate _root_.OAI.VelocityDetection.PeriodicSpace.realLift_add _root_.OAI.VelocityDetection.PeriodicSpace.realLift_apply _root_.OAI.VelocityDetection.PeriodicSpace.realLift_neg _root_.OAI.VelocityDetection.PeriodicSpace.realLift_ofPeriodic _root_.OAI.VelocityDetection.PeriodicSpace.realLift_smul _root_.OAI.VelocityDetection.PeriodicSpace.realLift_sub _root_.OAI.VelocityDetection.PeriodicSpace.realLift_zero _root_.OAI.VelocityDetection.PeriodicSpace.translate_add _root_.OAI.VelocityDetection.PeriodicSpace.translate_apply _root_.OAI.VelocityDetection.PeriodicSpace.translate_zero _root_.OAI.VelocityDetection.Periodization.lattice_add _root_.OAI.VelocityDetection.Periodization.lattice_zero _root_.OAI.VelocityDetection.RoutingArray.driftData_scalar _root_.OAI.VelocityDetection.SmoothProfiles.impulseData_scalar _root_.OAI.VelocityDetection.TailSpace.Jets.averageL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.average_zero_scale _root_.OAI.VelocityDetection.TailSpace.Jets.differentiateL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_average _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_entry _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_heat _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_translate _root_.OAI.VelocityDetection.TailSpace.Jets.entry_ofSmoothCompact _root_.OAI.VelocityDetection.TailSpace.Jets.evaluate_apply _root_.OAI.VelocityDetection.TailSpace.Jets.glue_value _root_.OAI.VelocityDetection.TailSpace.Jets.gradient_add _root_.OAI.VelocityDetection.TailSpace.Jets.gradient_smul _root_.OAI.VelocityDetection.TailSpace.Jets.gradient_zero _root_.OAI.VelocityDetection.TailSpace.Jets.heatExtension_of_nonneg _root_.OAI.VelocityDetection.TailSpace.Jets.heat_zero _root_.OAI.VelocityDetection.TailSpace.Jets.laplaceL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.laplace_heat _root_.OAI.VelocityDetection.TailSpace.Jets.norm_translate _root_.OAI.VelocityDetection.TailSpace.Jets.productL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.restrictL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_entry _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_product _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_restrict _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_value _root_.OAI.VelocityDetection.TailSpace.Jets.translate_add _root_.OAI.VelocityDetection.TailSpace.Jets.translate_entry _root_.OAI.VelocityDetection.TailSpace.Jets.translate_value _root_.OAI.VelocityDetection.TailSpace.Jets.translate_zero _root_.OAI.VelocityDetection.TailSpace.Jets.value_add _root_.OAI.VelocityDetection.TailSpace.Jets.value_ofSmoothCompact _root_.OAI.VelocityDetection.TailSpace.Jets.value_ofSupportedCurve _root_.OAI.VelocityDetection.TailSpace.Jets.value_ofValue _root_.OAI.VelocityDetection.TailSpace.Jets.value_product _root_.OAI.VelocityDetection.TailSpace.Jets.value_smul _root_.OAI.VelocityDetection.TailSpace.Jets.wordPartial_cons _root_.OAI.VelocityDetection.TailSpace.Jets.wordPartial_nil _root_.OAI.VelocityDetection.TailSpace.eval_apply _root_.OAI.VelocityDetection.TailSpace.mul_apply _root_.OAI.VelocityDetection.TailSpace.norm_translate _root_.OAI.VelocityDetection.TailSpace.ofCompact_apply _root_.OAI.VelocityDetection.TailSpace.toC0_apply _root_.OAI.VelocityDetection.TailSpace.toL1_apply _root_.OAI.VelocityDetection.TailSpace.translate_add _root_.OAI.VelocityDetection.TailSpace.translate_apply _root_.OAI.VelocityDetection.TailSpace.translate_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection.MovingCutoff
open scoped BigOperators Topology ContDiff
open Set Function Filter
open MeasureTheory SpatialCalculus

theorem hasDerivAt_capture {n : ℕ} {φ : Coord n → ℝ}
    {ρ : ℝ → Coord n → ℝ} {c : ℝ → Coord n} {a : Coord n → Coord n}
    {g : Coord n → ℝ} {ν t : ℝ}
    (hφ : ContDiff ℝ 2 φ) (hφc : HasCompactSupport φ)
    (hρ : ContDiff ℝ 2 (uncurry ρ)) (hc : ContDiff ℝ 1 c)
    (ha : ∀ i, ContDiff ℝ 1 (fun X => a X i)) (hg : Continuous g)
    (hdiv : ∀ X, (∑ i, partialD i (fun Y => a Y i) X) = 0)
    (heq : ∀ X, deriv (fun s => ρ s X) t + (∑ i, a X i * partialD i (ρ t) X) =
      ν * laplacian (fun _ => ρ t) 0 X + g X) :
    HasDerivAt (fun s => ∫ X, φ (X - c s) * ρ s X)
      ((∫ X, fderiv ℝ φ (X - c t) (a X - deriv c t) * ρ t X) +
        ν * (∫ X, laplacian (fun _ => φ) 0 (X - c t) * ρ t X) +
        ∫ X, φ (X - c t) * g X) t := by
  let ψ : Coord n → ℝ := fun X => φ (X - c t)
  have hψ : ContDiff ℝ 2 ψ := hφ.comp (contDiff_id.sub contDiff_const)
  have hψc : HasCompactSupport ψ := hφc.comp_homeomorph (Homeomorph.subRight (c t))
  have hψ1 := hψ.of_le (show (1 : ℕ∞ω) ≤ 2 by norm_num)
  have hψd := hψ.differentiable (by norm_num)
  have hρt : ContDiff ℝ 2 (ρ t) := hρ.comp (contDiff_const.prodMk contDiff_id)
  have hdt (X : Coord n) : deriv (fun s => ρ s X) t =
      fderiv ℝ (uncurry ρ) (t, X) (1, 0) := by
    have hd : HasFDerivAt (uncurry ρ) (fderiv ℝ (uncurry ρ) (t, X)) (t, X) :=
      (hρ.differentiable (by norm_num) (t, X)).hasFDerivAt
    exact (hd.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t X))).deriv
  have hdtc : Continuous (fun X => deriv (fun s => ρ s X) t) := by
    simp_rw [hdt]
    exact ((hρ.continuous_fderiv (by norm_num)).comp (continuous_const.prodMk continuous_id)).clm_apply
      continuous_const
  have hi : Integrable (fun X => ψ X * deriv (fun s => ρ s X) t) :=
    (hψ.continuous.mul hdtc).integrable_of_hasCompactSupport hψc.mul_right
  have hj : Integrable (fun X => fderiv ℝ ψ X (deriv c t) * ρ t X) :=
    (((hψ.continuous_fderiv (by norm_num)).clm_apply continuous_const).mul hρt.continuous)
      |>.integrable_of_hasCompactSupport (hψc.fderiv_apply ℝ _).mul_right
  have hI := CompactIntegral.hasDerivAt_moving_capture
    (hφ.of_le (show (1 : ℕ∞ω) ≤ 2 by norm_num)) hφc
    (hρ.of_le (show (1 : ℕ∞ω) ≤ 2 by norm_num)) hc t
  have hid : (∫ X, φ (X - c t) * deriv (fun s => ρ s X) t -
      fderiv ℝ φ (X - c t) (deriv c t) * ρ t X) =
      (∫ X, ψ X * deriv (fun s => ρ s X) t) -
        (∫ X, fderiv ℝ ψ X (deriv c t) * ρ t X) := by
    simpa only [ψ, fderiv_comp_sub] using integral_sub hi hj
  rw [hid] at hI
  have hweak := weak_scalar_equation hψ hψc hρt hg ha hdiv heq
  simp_rw [← fderiv_apply_eq_sum hψd] at hweak
  rw [hweak] at hI
  have hca : Continuous a := continuous_pi (fun i => (ha i).continuous)
  have htranssupp : HasCompactSupport (fun X => fderiv ℝ ψ X (a X)) := by
    apply (hψc.fderiv ℝ).mono
    intro X hX hzero
    apply hX
    simp only [hzero, zero_apply]
  have haint : Integrable (fun X => fderiv ℝ ψ X (a X) * ρ t X) :=
    (((hψ.continuous_fderiv (by norm_num)).clm_apply hca).mul hρt.continuous)
      |>.integrable_of_hasCompactSupport htranssupp.mul_right
  have hdrift : (∫ X, fderiv ℝ φ (X - c t) (a X - deriv c t) * ρ t X) =
      (∫ X, fderiv ℝ ψ X (a X) * ρ t X) -
        (∫ X, fderiv ℝ ψ X (deriv c t) * ρ t X) := by
    simpa only [ψ, fderiv_comp_sub, map_sub, sub_mul] using integral_sub haint hj
  have hlap : (∫ X, laplacian (fun _ => φ) 0 (X - c t) * ρ t X) =
      ∫ X, laplacian (fun _ => ψ) 0 X * ρ t X := by
    apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro X
    dsimp only
    rw [show laplacian (fun _ => ψ) 0 X = laplacian (fun _ => φ) 0 (X - c t) from
      laplacian_translate (fun _ => φ) (fun _ => c t) 0 X]
  apply hI.congr_deriv
  rw [hdrift, hlap]
  dsimp only [ψ]
  ring

theorem differentiable_capture {R : ℝ} (hR : 0 < R)
    {ρ : ScalarField 2} {c : ℝ → Coord 2}
    (hρ : ContDiff ℝ 1 (uncurry ρ)) (hc : ContDiff ℝ 1 c) :
    Differentiable ℝ (capture R c ρ) := by
  intro t
  exact (CompactIntegral.hasDerivAt_moving_capture
    ((Cutoff.contDiff_cutoff R).of_le (show (1 : ℕ∞ω) ≤ 2 by norm_num))
    (Cutoff.hasCompactSupport_cutoff hR) hρ hc t).differentiableAt

theorem cutoff_transport_eq_zero {R : ℝ} (hR : 0 < R)
    (X c a G : Coord 2) (hplateau : (∀ i, |X i - c i| ≤ R) → a = G) :
    fderiv ℝ (Cutoff.cutoff R) (X - c) (a - G) = 0 := by
  by_cases hX : ∀ i, |X i - c i| ≤ R
  · rw [hplateau hX, sub_self, map_zero]
  · obtain ⟨j, hj⟩ := not_forall.mp hX
    rw [fderiv_apply_eq_sum ((Cutoff.contDiff_cutoff R).differentiable (by norm_num))]
    apply Finset.sum_eq_zero
    intro i _
    have hz : partialD i (Cutoff.cutoff R) (X - c) = 0 :=
      Cutoff.spatialD_cutoff_zero_of_large hR ⟨j, (lt_of_not_ge hj).le⟩ i 0
    rw [hz, mul_zero]

theorem hasDerivAt_capture_of_plateau {R ν t : ℝ} (hR : 0 < R)
    {ρ : ScalarField 2} {c : ℝ → Coord 2} {a : Coord 2 → Coord 2}
    {g : Coord 2 → ℝ}
    (hρ : ContDiff ℝ 2 (uncurry ρ)) (hc : ContDiff ℝ 1 c)
    (ha : ∀ i, ContDiff ℝ 1 (fun X => a X i)) (hg : Continuous g)
    (hdiv : ∀ X, (∑ i, partialD i (fun Y => a Y i) X) = 0)
    (heq : ∀ X, deriv (fun s => ρ s X) t + (∑ i, a X i * partialD i (ρ t) X) =
      ν * laplacian (fun _ => ρ t) 0 X + g X)
    (hplateau : ∀ X, (∀ i, |X i - c t i| ≤ R) → a X = deriv c t) :
    HasDerivAt (capture R c ρ)
      (ν * (∫ X, laplacian (fun _ => Cutoff.cutoff R) 0 (X - c t) * ρ t X) +
        ∫ X, Cutoff.cutoff R (X - c t) * g X) t := by
  have hid := hasDerivAt_capture (Cutoff.contDiff_cutoff R)
    (Cutoff.hasCompactSupport_cutoff hR) hρ hc ha hg hdiv heq
  unfold capture
  simpa only [cutoff_transport_eq_zero hR _ _ _ _ (hplateau _), zero_mul,
    integral_zero, zero_add] using hid

theorem capture_source_eq {R : ℝ} (hR : 0 < R) (c : Coord 2) (g : Coord 2 → ℝ)
    (hsource : ∀ X, g X ≠ 0 → ∀ i, |X i - c i| ≤ R / 2) :
    (∫ X, Cutoff.cutoff R (X - c) * g X) = ∫ X, g X := by
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro X
  dsimp only
  by_cases hX : g X = 0
  · simp only [hX, mul_zero]
  · have h := Cutoff.cutoff_one hR (hsource X hX)
    change Cutoff.cutoff R (X - c) = 1 at h
    rw [h, one_mul]

theorem capture_deriv_lower {R ν t : ℝ} (hR : 0 < R) (hν : 0 ≤ ν)
    {ρ : ScalarField 2} {c : ℝ → Coord 2} {a : Coord 2 → Coord 2}
    {g : Coord 2 → ℝ}
    (hρ : ContDiff ℝ 2 (uncurry ρ)) (hc : ContDiff ℝ 1 c)
    (ha : ∀ i, ContDiff ℝ 1 (fun X => a X i)) (hg : Continuous g)
    (hdiv : ∀ X, (∑ i, partialD i (fun Y => a Y i) X) = 0)
    (heq : ∀ X, deriv (fun s => ρ s X) t + (∑ i, a X i * partialD i (ρ t) X) =
      ν * laplacian (fun _ => ρ t) 0 X + g X)
    (hplateau : ∀ X, (∀ i, |X i - c t i| ≤ R) → a X = deriv c t)
    (hρint : Integrable (ρ t)) (hρ0 : ∀ X, 0 ≤ ρ t X)
    (hmass : (∫ X, ρ t X) ≤ 1)
    (hsource : ∀ X, g X ≠ 0 → ∀ i, |X i - c t i| ≤ R / 2) :
    -(ν * 3000 / R ^ 2) + (∫ X, g X) ≤ deriv (capture R c ρ) t := by
  rw [(hasDerivAt_capture_of_plateau hR hρ hc ha hg hdiv heq hplateau).deriv,
    capture_source_eq hR _ _ hsource]
  linarith [Cutoff.integral_laplacian_mul_lower hR hν (c t) hρint hρ0 hmass]

theorem retention_on_interval {R ν α β : ℝ} (hR : 0 < R) (hν : 0 ≤ ν) (hαβ : α ≤ β)
    {ρ : ScalarField 2} {c : ℝ → Coord 2} {a : ℝ → Coord 2 → Coord 2}
    {g : ScalarField 2} {M : ℝ → ℝ}
    (hρ : ContDiff ℝ 2 (uncurry ρ)) (hc : ContDiff ℝ 1 c)
    (hM : ContinuousOn M (Icc α β))
    (hM' : ∀ t ∈ Ioo α β, HasDerivAt M (∫ X, g t X) t)
    (ha : ∀ t ∈ Ioo α β, ∀ i, ContDiff ℝ 1 (fun X => a t X i))
    (hg : ∀ t ∈ Ioo α β, Continuous (g t))
    (hdiv : ∀ t ∈ Ioo α β, ∀ X, (∑ i, partialD i (fun Y => a t Y i) X) = 0)
    (heq : ∀ t ∈ Ioo α β, ∀ X,
      deriv (fun s => ρ s X) t + (∑ i, a t X i * partialD i (ρ t) X) =
      ν * laplacian (fun _ => ρ t) 0 X + g t X)
    (hplateau : ∀ t ∈ Ioo α β, ∀ X, (∀ i, |X i - c t i| ≤ R) → a t X = deriv c t)
    (hρint : ∀ t ∈ Ioo α β, Integrable (ρ t))
    (hρ0 : ∀ t ∈ Ioo α β, ∀ X, 0 ≤ ρ t X)
    (hmass : ∀ t ∈ Ioo α β, (∫ X, ρ t X) ≤ 1)
    (hsource : ∀ t ∈ Ioo α β, ∀ X, g t X ≠ 0 → ∀ i, |X i - c t i| ≤ R / 2) :
    M β - capture R c ρ β ≤ M α - capture R c ρ α + (ν * 3000 / R ^ 2) * (β - α) := by
  have hI := differentiable_capture hR (hρ.of_le (show (1 : ℕ∞ω) ≤ 2 by norm_num)) hc
  have hcont : ContinuousOn (fun t => capture R c ρ t - M t) (Icc α β) :=
    hI.continuous.continuousOn.sub hM
  have hdiff : DifferentiableOn ℝ (fun t => capture R c ρ t - M t) (interior (Icc α β)) := by
    rw [interior_Icc]
    intro t ht
    exact ((hI t).sub (hM' t ht).differentiableAt).differentiableWithinAt
  have hbound : ∀ t ∈ interior (Icc α β), -(ν * 3000 / R ^ 2) ≤
      deriv (fun s => capture R c ρ s - M s) t := by
    rw [interior_Icc]
    intro t ht
    have hd := ((hI t).hasDerivAt.sub (hM' t ht)).deriv
    change deriv (fun s => capture R c ρ s - M s) t = _ at hd
    rw [hd]
    have h := capture_deriv_lower hR hν hρ hc (ha t ht) (hg t ht)
      (hdiv t ht) (heq t ht) (hplateau t ht) (hρint t ht) (hρ0 t ht) (hmass t ht) (hsource t ht)
    linarith
  have h := (convex_Icc α β).mul_sub_le_image_sub_of_le_deriv hcont hdiff hbound
    α ⟨le_rfl, hαβ⟩ β ⟨hαβ, le_rfl⟩ hαβ
  linarith

end VelocityDetection.MovingCutoff
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_CutoffRetention
attribute [-instance] _root_.OAI.VelocityDetection.TailSpace.Jets.instCompleteSpaceSubtypeDataMemSubmoduleRealCompatibleJets _root_.OAI.VelocityDetection.TailSpace.Jets.instNormedAddCommGroupSubtypeDataMemSubmoduleRealCompatibleJets _root_.OAI.VelocityDetection.TailSpace.Jets.instNormedSpaceRealSubtypeDataMemSubmoduleCompatibleJets _root_.OAI.VelocityDetection.TailSpace.instCompleteSpaceSubtypeProdZeroAtInftyContinuousMapCoordRealAEEqFunVolumeMemAddSubgroupLpOfNatENNRealSubmoduleCompatible
attribute [-simp] _root_.OAI.VelocityDetection.Cylinder.join_split _root_.OAI.VelocityDetection.HeatKernels.integral_kernel _root_.OAI.VelocityDetection.HeatKernels.integral_normal _root_.OAI.VelocityDetection.HeatKernels.normal_two_neg _root_.OAI.VelocityDetection.JointCalculus.horizontalLinear_apply _root_.OAI.VelocityDetection.JointCalculus.projection_apply _root_.OAI.VelocityDetection.MildScalar.SupportedData.curve_apply _root_.OAI.VelocityDetection.MildScalar.SupportedData.jets_value _root_.OAI.VelocityDetection.MildScalar.driftKernel_apply _root_.OAI.VelocityDetection.MildScalar.extend_lowerCurve _root_.OAI.VelocityDetection.MildScalar.lowerCurve_apply _root_.OAI.VelocityDetection.MildScalar.shortCurve_apply _root_.OAI.VelocityDetection.MildScalar.valueTailL_apply _root_.OAI.VelocityDetection.Observation.horizontal_join _root_.OAI.VelocityDetection.Observation.planeMass_lift _root_.OAI.VelocityDetection.PeriodicMild.PeriodicData.jets_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.averageL_apply _root_.OAI.VelocityDetection.PeriodicSpace.Jets.average_zero_scale _root_.OAI.VelocityDetection.PeriodicSpace.Jets.differentiate_average _root_.OAI.VelocityDetection.PeriodicSpace.Jets.differentiate_translate _root_.OAI.VelocityDetection.PeriodicSpace.Jets.evaluate_apply _root_.OAI.VelocityDetection.PeriodicSpace.Jets.glue_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_smul _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_zero _root_.OAI.VelocityDetection.PeriodicSpace.Jets.norm_translate _root_.OAI.VelocityDetection.PeriodicSpace.Jets.restrict_ofPeriodicCurve _root_.OAI.VelocityDetection.PeriodicSpace.Jets.restrict_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_entry _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_zero _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofPeriodicCurve _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofSmoothPeriodic _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofValue _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_product _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_smul _root_.OAI.VelocityDetection.PeriodicSpace.Jets.wordPartial_cons _root_.OAI.VelocityDetection.PeriodicSpace.Jets.wordPartial_nil _root_.OAI.VelocityDetection.PeriodicSpace.cover_add _root_.OAI.VelocityDetection.PeriodicSpace.cover_sub _root_.OAI.VelocityDetection.PeriodicSpace.cover_zero _root_.OAI.VelocityDetection.PeriodicSpace.mul_apply _root_.OAI.VelocityDetection.PeriodicSpace.norm_realLift _root_.OAI.VelocityDetection.PeriodicSpace.norm_translate _root_.OAI.VelocityDetection.PeriodicSpace.realLift_add _root_.OAI.VelocityDetection.PeriodicSpace.realLift_apply _root_.OAI.VelocityDetection.PeriodicSpace.realLift_neg _root_.OAI.VelocityDetection.PeriodicSpace.realLift_ofPeriodic _root_.OAI.VelocityDetection.PeriodicSpace.realLift_smul _root_.OAI.VelocityDetection.PeriodicSpace.realLift_sub _root_.OAI.VelocityDetection.PeriodicSpace.realLift_zero _root_.OAI.VelocityDetection.PeriodicSpace.translate_add _root_.OAI.VelocityDetection.PeriodicSpace.translate_apply _root_.OAI.VelocityDetection.PeriodicSpace.translate_zero _root_.OAI.VelocityDetection.Periodization.lattice_add _root_.OAI.VelocityDetection.Periodization.lattice_zero _root_.OAI.VelocityDetection.RoutingArray.driftData_scalar _root_.OAI.VelocityDetection.SmoothProfiles.impulseData_scalar _root_.OAI.VelocityDetection.TailSpace.Jets.averageL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.average_zero_scale _root_.OAI.VelocityDetection.TailSpace.Jets.differentiateL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_average _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_entry _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_heat _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_translate _root_.OAI.VelocityDetection.TailSpace.Jets.entry_ofSmoothCompact _root_.OAI.VelocityDetection.TailSpace.Jets.evaluate_apply _root_.OAI.VelocityDetection.TailSpace.Jets.glue_value _root_.OAI.VelocityDetection.TailSpace.Jets.gradient_add _root_.OAI.VelocityDetection.TailSpace.Jets.gradient_smul _root_.OAI.VelocityDetection.TailSpace.Jets.gradient_zero _root_.OAI.VelocityDetection.TailSpace.Jets.heatExtension_of_nonneg _root_.OAI.VelocityDetection.TailSpace.Jets.heat_zero _root_.OAI.VelocityDetection.TailSpace.Jets.laplaceL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.laplace_heat _root_.OAI.VelocityDetection.TailSpace.Jets.norm_translate _root_.OAI.VelocityDetection.TailSpace.Jets.productL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.restrictL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_entry _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_product _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_restrict _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_value _root_.OAI.VelocityDetection.TailSpace.Jets.translate_add _root_.OAI.VelocityDetection.TailSpace.Jets.translate_entry _root_.OAI.VelocityDetection.TailSpace.Jets.translate_value _root_.OAI.VelocityDetection.TailSpace.Jets.translate_zero _root_.OAI.VelocityDetection.TailSpace.Jets.value_add _root_.OAI.VelocityDetection.TailSpace.Jets.value_ofSmoothCompact _root_.OAI.VelocityDetection.TailSpace.Jets.value_ofSupportedCurve _root_.OAI.VelocityDetection.TailSpace.Jets.value_ofValue _root_.OAI.VelocityDetection.TailSpace.Jets.value_product _root_.OAI.VelocityDetection.TailSpace.Jets.value_smul _root_.OAI.VelocityDetection.TailSpace.Jets.wordPartial_cons _root_.OAI.VelocityDetection.TailSpace.Jets.wordPartial_nil _root_.OAI.VelocityDetection.TailSpace.eval_apply _root_.OAI.VelocityDetection.TailSpace.mul_apply _root_.OAI.VelocityDetection.TailSpace.norm_translate _root_.OAI.VelocityDetection.TailSpace.ofCompact_apply _root_.OAI.VelocityDetection.TailSpace.toC0_apply _root_.OAI.VelocityDetection.TailSpace.toL1_apply _root_.OAI.VelocityDetection.TailSpace.translate_add _root_.OAI.VelocityDetection.TailSpace.translate_apply _root_.OAI.VelocityDetection.TailSpace.translate_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection.MovingCutoff
open scoped BigOperators Topology ContDiff
open Set Function Filter
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ContDiff
open SpatialCalculus

theorem capture_le_of_radius_doubled {R S t : ℝ} (hR : 0 < R) (hRS : 2 * R ≤ S)
    {ρ : ScalarField 2} {c d : ℝ → Coord 2} (hcd : c t = d t)
    (hρ : Integrable (ρ t)) (hρ0 : ∀ X, 0 ≤ ρ t X) :
    capture R c ρ t ≤ capture S d ρ t := by
  dsimp only [capture]
  rw [hcd]
  apply CutoffObservation.capture_monotone_at_change hρ hρ0
    (((Cutoff.contDiff_cutoff R).continuous.comp (continuous_id.sub continuous_const)).aestronglyMeasurable)
    (fun X => (Cutoff.cutoff_mem_Icc R (X - d t)).1)
    (fun X => (Cutoff.cutoff_mem_Icc R (X - d t)).2)
    (((Cutoff.contDiff_cutoff S).continuous.comp (continuous_id.sub continuous_const)).aestronglyMeasurable)
    (fun X => (Cutoff.cutoff_mem_Icc S (X - d t)).1)
    (fun X => (Cutoff.cutoff_mem_Icc S (X - d t)).2)
  intro X hX
  exact Cutoff.cutoff_one_on_support hR hRS hX

theorem retention_at_joints {ν : ℝ} (hν : 0 ≤ ν)
    {R τ : ℕ → ℝ} (hR : ∀ n, 0 < R n) (hτ : ∀ n, τ n ≤ τ (n + 1))
    (hRnext : ∀ n, 2 * R n ≤ R (n + 1))
    {ρ : ScalarField 2} {c : ℕ → ℝ → Coord 2} {a : ℝ → Coord 2 → Coord 2}
    {g : ScalarField 2} {M : ℝ → ℝ}
    (hρ : ContDiff ℝ 2 (uncurry ρ)) (hc : ∀ n, ContDiff ℝ 1 (c n))
    (hjoin : ∀ n, c n (τ (n + 1)) = c (n + 1) (τ (n + 1)))
    (hM : ∀ n, ContinuousOn M (Icc (τ n) (τ (n + 1))))
    (hM' : ∀ n t, t ∈ Ioo (τ n) (τ (n + 1)) → HasDerivAt M (∫ X, g t X) t)
    (ha : ∀ n t, t ∈ Ioo (τ n) (τ (n + 1)) →
      ∀ i, ContDiff ℝ 1 (fun X => a t X i))
    (hg : ∀ n t, t ∈ Ioo (τ n) (τ (n + 1)) → Continuous (g t))
    (hdiv : ∀ n t, t ∈ Ioo (τ n) (τ (n + 1)) →
      ∀ X, (∑ i, partialD i (fun Y => a t Y i) X) = 0)
    (heq : ∀ n t, t ∈ Ioo (τ n) (τ (n + 1)) → ∀ X,
      deriv (fun s => ρ s X) t + (∑ i, a t X i * partialD i (ρ t) X) =
        ν * laplacian (fun _ => ρ t) 0 X + g t X)
    (n : ℕ)
    (hplateau : ∀ k < n, ∀ t, t ∈ Ioo (τ k) (τ (k + 1)) → ∀ X,
      (∀ i, |X i - c k t i| ≤ R k) → a t X = deriv (c k) t)
    (hρint : ∀ n t, t ∈ Icc (τ n) (τ (n + 1)) → Integrable (ρ t))
    (hρ0 : ∀ n t, t ∈ Icc (τ n) (τ (n + 1)) → ∀ X, 0 ≤ ρ t X)
    (hmass : ∀ n t, t ∈ Ioo (τ n) (τ (n + 1)) → (∫ X, ρ t X) ≤ 1)
    (hsource : ∀ n t, t ∈ Ioo (τ n) (τ (n + 1)) → ∀ X,
      g t X ≠ 0 → ∀ i, |X i - c n t i| ≤ R n / 2) :
    M (τ n) - capture (R n) (c n) ρ (τ n) ≤
      M (τ 0) - capture (R 0) (c 0) ρ (τ 0) +
        ∑ k ∈ Finset.range n, (ν * 3000 / (R k) ^ 2) * (τ (k + 1) - τ k) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have ih' := ih (fun k hk => hplateau k (Nat.lt_succ_of_lt hk))
    have hstep := retention_on_interval (hR n) hν (hτ n) hρ (hc n) (hM n)
      (hM' n) (ha n) (hg n) (hdiv n) (heq n) (hplateau n (Nat.lt_succ_self n))
      (fun t ht => hρint n t ⟨ht.1.le, ht.2.le⟩)
      (fun t ht => hρ0 n t ⟨ht.1.le, ht.2.le⟩) (hmass n) (hsource n)
    have hchange := capture_le_of_radius_doubled (hR n) (hRnext n) (hjoin n)
      (hρint n _ ⟨hτ n, le_rfl⟩) (hρ0 n _ ⟨hτ n, le_rfl⟩)
    rw [Finset.sum_range_succ]
    linarith [ih']

theorem retention_le_series {ν : ℝ} (hν : 0 ≤ ν)
    {R τ : ℕ → ℝ} (hR : ∀ n, 0 < R n) (hτ : ∀ n, τ n ≤ τ (n + 1))
    (hRnext : ∀ n, 2 * R n ≤ R (n + 1))
    {ρ : ScalarField 2} {c : ℕ → ℝ → Coord 2} {a : ℝ → Coord 2 → Coord 2}
    {g : ScalarField 2} {M : ℝ → ℝ}
    (hρ : ContDiff ℝ 2 (uncurry ρ)) (hc : ∀ n, ContDiff ℝ 1 (c n))
    (hjoin : ∀ n, c n (τ (n + 1)) = c (n + 1) (τ (n + 1)))
    (hM : ∀ n, ContinuousOn M (Icc (τ n) (τ (n + 1))))
    (hM' : ∀ n t, t ∈ Ioo (τ n) (τ (n + 1)) → HasDerivAt M (∫ X, g t X) t)
    (ha : ∀ n t, t ∈ Ioo (τ n) (τ (n + 1)) →
      ∀ i, ContDiff ℝ 1 (fun X => a t X i))
    (hg : ∀ n t, t ∈ Ioo (τ n) (τ (n + 1)) → Continuous (g t))
    (hdiv : ∀ n t, t ∈ Ioo (τ n) (τ (n + 1)) →
      ∀ X, (∑ i, partialD i (fun Y => a t Y i) X) = 0)
    (heq : ∀ n t, t ∈ Ioo (τ n) (τ (n + 1)) → ∀ X,
      deriv (fun s => ρ s X) t + (∑ i, a t X i * partialD i (ρ t) X) =
        ν * laplacian (fun _ => ρ t) 0 X + g t X)
    {n : ℕ}
    (hplateau : ∀ k ≤ n, ∀ t, t ∈ Ioo (τ k) (τ (k + 1)) → ∀ X,
      (∀ i, |X i - c k t i| ≤ R k) → a t X = deriv (c k) t)
    (hρint : ∀ n t, t ∈ Icc (τ n) (τ (n + 1)) → Integrable (ρ t))
    (hρ0 : ∀ n t, t ∈ Icc (τ n) (τ (n + 1)) → ∀ X, 0 ≤ ρ t X)
    (hmass : ∀ n t, t ∈ Ioo (τ n) (τ (n + 1)) → (∫ X, ρ t X) ≤ 1)
    (hsource : ∀ n t, t ∈ Ioo (τ n) (τ (n + 1)) → ∀ X,
      g t X ≠ 0 → ∀ i, |X i - c n t i| ≤ R n / 2)
    (hsum : Summable (fun n => (ν * 3000 / (R n) ^ 2) * (τ (n + 1) - τ n)))
    {t : ℝ} (ht : t ∈ Icc (τ n) (τ (n + 1))) :
    M t - capture (R n) (c n) ρ t ≤
      M (τ 0) - capture (R 0) (c 0) ρ (τ 0) +
        ∑' k, (ν * 3000 / (R k) ^ 2) * (τ (k + 1) - τ k) := by
  have hsub : Ioo (τ n) t ⊆ Ioo (τ n) (τ (n + 1)) := by
    intro s hs
    exact ⟨hs.1, hs.2.trans_le ht.2⟩
  have hstep := retention_on_interval (hR n) hν ht.1 hρ (hc n)
    ((hM n).mono (Icc_subset_Icc le_rfl ht.2))
    (fun s hs => hM' n s (hsub hs)) (fun s hs => ha n s (hsub hs))
    (fun s hs => hg n s (hsub hs)) (fun s hs => hdiv n s (hsub hs))
    (fun s hs => heq n s (hsub hs)) (fun s hs => hplateau n le_rfl s (hsub hs))
    (fun s hs => hρint n s ⟨hs.1.le, hs.2.le.trans ht.2⟩)
    (fun s hs => hρ0 n s ⟨hs.1.le, hs.2.le.trans ht.2⟩)
    (fun s hs => hmass n s (hsub hs)) (fun s hs => hsource n s (hsub hs))
  have hstart := retention_at_joints hν hR hτ hRnext hρ hc hjoin hM hM'
    ha hg hdiv heq n (fun k hk => hplateau k hk.le) hρint hρ0 hmass hsource
  have htail (k : ℕ) : 0 ≤ (ν * 3000 / (R k) ^ 2) * (τ (k + 1) - τ k) :=
    mul_nonneg (by positivity) (sub_nonneg.mpr (hτ k))
  have hsum_le := hsum.sum_le_tsum (Finset.range (n + 1)) (fun k _ => htail k)
  rw [Finset.sum_range_succ] at hsum_le
  have htime : (ν * 3000 / (R n) ^ 2) * (t - τ n) ≤
      (ν * 3000 / (R n) ^ 2) * (τ (n + 1) - τ n) :=
    mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2 _) (by positivity)
  linarith

end VelocityDetection.MovingCutoff
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_CylinderDLift
attribute [-instance] _root_.OAI.VelocityDetection.PeriodicSpace.Jets.instNormedAddCommGroupSubtypeDataMemSubmoduleRealCompatibleJets _root_.OAI.VelocityDetection.TailSpace.Jets.instCompleteSpaceSubtypeDataMemSubmoduleRealCompatibleJets _root_.OAI.VelocityDetection.TailSpace.Jets.instNormedAddCommGroupSubtypeDataMemSubmoduleRealCompatibleJets _root_.OAI.VelocityDetection.TailSpace.Jets.instNormedSpaceRealSubtypeDataMemSubmoduleCompatibleJets _root_.OAI.VelocityDetection.TailSpace.instCompleteSpaceSubtypeProdZeroAtInftyContinuousMapCoordRealAEEqFunVolumeMemAddSubgroupLpOfNatENNRealSubmoduleCompatible
attribute [-simp] _root_.OAI.VelocityDetection.HeatKernels.integral_kernel _root_.OAI.VelocityDetection.HeatKernels.integral_normal _root_.OAI.VelocityDetection.HeatKernels.normal_two_neg _root_.OAI.VelocityDetection.JointCalculus.horizontalLinear_apply _root_.OAI.VelocityDetection.JointCalculus.projection_apply _root_.OAI.VelocityDetection.MildScalar.SupportedData.curve_apply _root_.OAI.VelocityDetection.MildScalar.SupportedData.jets_value _root_.OAI.VelocityDetection.MildScalar.driftKernel_apply _root_.OAI.VelocityDetection.MildScalar.extend_lowerCurve _root_.OAI.VelocityDetection.MildScalar.lowerCurve_apply _root_.OAI.VelocityDetection.MildScalar.shortCurve_apply _root_.OAI.VelocityDetection.MildScalar.valueTailL_apply _root_.OAI.VelocityDetection.Observation.horizontal_join _root_.OAI.VelocityDetection.Observation.planeMass_lift _root_.OAI.VelocityDetection.PeriodicMild.PeriodicData.jets_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.averageL_apply _root_.OAI.VelocityDetection.PeriodicSpace.Jets.average_zero_scale _root_.OAI.VelocityDetection.PeriodicSpace.Jets.differentiate_average _root_.OAI.VelocityDetection.PeriodicSpace.Jets.differentiate_translate _root_.OAI.VelocityDetection.PeriodicSpace.Jets.evaluate_apply _root_.OAI.VelocityDetection.PeriodicSpace.Jets.glue_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_smul _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_zero _root_.OAI.VelocityDetection.PeriodicSpace.Jets.norm_translate _root_.OAI.VelocityDetection.PeriodicSpace.Jets.restrict_ofPeriodicCurve _root_.OAI.VelocityDetection.PeriodicSpace.Jets.restrict_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_entry _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_zero _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofPeriodicCurve _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofSmoothPeriodic _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofValue _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_product _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_smul _root_.OAI.VelocityDetection.PeriodicSpace.Jets.wordPartial_cons _root_.OAI.VelocityDetection.PeriodicSpace.Jets.wordPartial_nil _root_.OAI.VelocityDetection.PeriodicSpace.cover_add _root_.OAI.VelocityDetection.PeriodicSpace.cover_sub _root_.OAI.VelocityDetection.PeriodicSpace.cover_zero _root_.OAI.VelocityDetection.PeriodicSpace.mul_apply _root_.OAI.VelocityDetection.PeriodicSpace.norm_realLift _root_.OAI.VelocityDetection.PeriodicSpace.norm_translate _root_.OAI.VelocityDetection.PeriodicSpace.realLift_add _root_.OAI.VelocityDetection.PeriodicSpace.realLift_apply _root_.OAI.VelocityDetection.PeriodicSpace.realLift_neg _root_.OAI.VelocityDetection.PeriodicSpace.realLift_ofPeriodic _root_.OAI.VelocityDetection.PeriodicSpace.realLift_smul _root_.OAI.VelocityDetection.PeriodicSpace.realLift_sub _root_.OAI.VelocityDetection.PeriodicSpace.realLift_zero _root_.OAI.VelocityDetection.PeriodicSpace.translate_add _root_.OAI.VelocityDetection.PeriodicSpace.translate_apply _root_.OAI.VelocityDetection.PeriodicSpace.translate_zero _root_.OAI.VelocityDetection.Periodization.lattice_add _root_.OAI.VelocityDetection.Periodization.lattice_zero _root_.OAI.VelocityDetection.RoutingArray.driftData_scalar _root_.OAI.VelocityDetection.SmoothProfiles.impulseData_scalar _root_.OAI.VelocityDetection.TailSpace.Jets.averageL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.average_zero_scale _root_.OAI.VelocityDetection.TailSpace.Jets.differentiateL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_average _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_entry _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_heat _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_translate _root_.OAI.VelocityDetection.TailSpace.Jets.entry_ofSmoothCompact _root_.OAI.VelocityDetection.TailSpace.Jets.evaluate_apply _root_.OAI.VelocityDetection.TailSpace.Jets.glue_value _root_.OAI.VelocityDetection.TailSpace.Jets.gradient_add _root_.OAI.VelocityDetection.TailSpace.Jets.gradient_smul _root_.OAI.VelocityDetection.TailSpace.Jets.gradient_zero _root_.OAI.VelocityDetection.TailSpace.Jets.heatExtension_of_nonneg _root_.OAI.VelocityDetection.TailSpace.Jets.heat_zero _root_.OAI.VelocityDetection.TailSpace.Jets.laplaceL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.laplace_heat _root_.OAI.VelocityDetection.TailSpace.Jets.norm_translate _root_.OAI.VelocityDetection.TailSpace.Jets.productL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.restrictL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_entry _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_product _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_restrict _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_value _root_.OAI.VelocityDetection.TailSpace.Jets.translate_add _root_.OAI.VelocityDetection.TailSpace.Jets.translate_entry _root_.OAI.VelocityDetection.TailSpace.Jets.translate_value _root_.OAI.VelocityDetection.TailSpace.Jets.translate_zero _root_.OAI.VelocityDetection.TailSpace.Jets.value_add _root_.OAI.VelocityDetection.TailSpace.Jets.value_ofSmoothCompact _root_.OAI.VelocityDetection.TailSpace.Jets.value_ofSupportedCurve _root_.OAI.VelocityDetection.TailSpace.Jets.value_ofValue _root_.OAI.VelocityDetection.TailSpace.Jets.value_product _root_.OAI.VelocityDetection.TailSpace.Jets.value_smul _root_.OAI.VelocityDetection.TailSpace.Jets.wordPartial_cons _root_.OAI.VelocityDetection.TailSpace.Jets.wordPartial_nil _root_.OAI.VelocityDetection.TailSpace.mul_apply _root_.OAI.VelocityDetection.TailSpace.norm_translate _root_.OAI.VelocityDetection.TailSpace.ofCompact_apply _root_.OAI.VelocityDetection.TailSpace.toC0_apply _root_.OAI.VelocityDetection.TailSpace.toL1_apply _root_.OAI.VelocityDetection.TailSpace.translate_add _root_.OAI.VelocityDetection.TailSpace.translate_apply _root_.OAI.VelocityDetection.TailSpace.translate_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection.Cylinder
open scoped BigOperators Topology ContDiff
open Set Function Filter
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ContDiff
open scoped Topology ContDiff BigOperators
open scoped Topology ContDiff ZeroAtInfty

theorem D_lift {f : Coord 2 → ℝ} (hf : Differentiable ℝ f) (i : Fin 3) (x : Space) :
    D i (fun y : Space => f y.1) x = fderiv ℝ f x.1 (frame i).1 := by
  have hh := ((hf x.1).hasFDerivAt.comp x (hasFDerivAt_fst (p := x))).fderiv
  change fderiv ℝ (fun y : Space => f y.1) x = _ at hh
  simp only [D, hh, ContinuousLinearMap.comp_apply]
  rfl

theorem D_lift_eq {f : ScalarField 2} {t : ℝ}
    (hf : Differentiable ℝ (f t)) (i : Fin 3) (x : Space) :
    D i (fun y : Space => f t y.1) x = horizontalD i f t x.1 := by
  rw [D_lift hf]
  fin_cases i
  · change fderiv ℝ (f t) x.1 (frame 0).1 = spatialD 0 f t x.1
    rw [spatialD_eq_fderiv 0 t x.1 (hf x.1)]
    congr 1
    ext j
    fin_cases j <;> simp [frame]
  · change fderiv ℝ (f t) x.1 (frame 1).1 = spatialD 1 f t x.1
    rw [spatialD_eq_fderiv 1 t x.1 (hf x.1)]
    congr 1
    ext j
    fin_cases j <;> simp [frame]
  · simp [frame, horizontalD]

theorem slice_smooth {f : ScalarField 2} (hf : ContDiff ℝ ∞ (uncurry f)) (t : ℝ) :
    ContDiff ℝ ∞ (f t) :=
  hf.comp (contDiff_const.prodMk contDiff_id : ContDiff ℝ ∞ (fun X : Coord 2 => (t, X)))

theorem second_D_lift_eq {f : ScalarField 2}
    (hf : ContDiff ℝ ∞ (uncurry f)) (i k : Fin 3) (t : ℝ) (x : Space) :
    D k (D i (fun y : Space => f t y.1)) x = horizontalD k (horizontalD i f) t x.1 := by
  have hh : D i (fun y : Space => f t y.1) = fun y => horizontalD i f t y.1 :=
    funext (D_lift_eq ((slice_smooth hf t).differentiable (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)) i)
  rw [hh]
  exact D_lift_eq ((slice_smooth (contDiff_horizontalD hf i) t).differentiable (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)) k x

theorem horizontalD_tails {f : ScalarField 2}
    (hf : ∀ i, TailSpace.ContinuousTails (spatialD i f)) (i : Fin 3) :
    TailSpace.ContinuousTails (horizontalD i f) := by
  fin_cases i
  · exact hf 0
  · exact hf 1
  · exact TailSpace.continuousTails_zero

theorem second_horizontalD_tails {f : ScalarField 2}
    (hf : ∀ i k, TailSpace.ContinuousTails (spatialD k (spatialD i f))) (i k : Fin 3) :
    TailSpace.ContinuousTails (horizontalD k (horizontalD i f)) := by
  fin_cases i
  · exact horizontalD_tails (hf 0) k
  · exact horizontalD_tails (hf 1) k
  · have hh : horizontalD k (horizontalD 2 f) = fun _ _ => 0 := by
      funext t X
      fin_cases k <;> simp [horizontalD, spatialD]
    change TailSpace.ContinuousTails (horizontalD k (horizontalD (2 : Fin 3) f))
    rw [hh]
    exact TailSpace.continuousTails_zero

theorem comparisonClass_lift_of_tails (v : ℝ → Coord 2 → Vect)
    (hs : ∀ i, ContDiff ℝ ∞ (uncurry (fun t X => v t X i)))
    (hv : ∀ i, TailSpace.C1Tails (fun t X => v t X i))
    (hD : ∀ i k, TailSpace.ContinuousTails (spatialD k (fun t X => v t X i)))
    (hDD : ∀ i k l, TailSpace.ContinuousTails (spatialD l (spatialD k (fun t X => v t X i)))) :
    ComparisonClass (fun t x => v t x.1) (fun _ _ => 0) := by
  have hs' (t : ℝ) (i : Fin 3) : Differentiable ℝ (fun X => v t X i) :=
    (slice_smooth (hs i) t).differentiable (by simp)
  have hd (i k : Fin 3) := horizontalD_tails (hD i) k
  have hdd (i k l : Fin 3) := second_horizontalD_tails (hDD i) k l
  have Df (i k : Fin 3) (t : ℝ) : D k (fun x : Space => v t x.1 i) =
      fun x => horizontalD k (fun t X => v t X i) t x.1 :=
    funext (D_lift_eq (f := fun t X => v t X i) (hs' t i) k)
  have DDf (i k l : Fin 3) (t : ℝ) : D l (D k (fun x : Space => v t x.1 i)) =
      fun x => horizontalD l (horizontalD k (fun t X => v t X i)) t x.1 :=
    funext (second_D_lift_eq (hs i) k l t)
  have Dz (k : Fin 3) : D k (fun _ : Space => (0 : ℝ)) = fun _ => 0 := by
    funext x
    simp [D, fderiv_const_apply]
  have pull : Continuous (fun q : ℝ × Space => (q.1, q.2.1)) :=
    continuous_fst.prodMk (continuous_fst.comp continuous_snd)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro T hT
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro t ht
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro i
        have hi : ContDiff ℝ 2 (fun X => v t X i) := (slice_smooth (hs i) t).of_le (by decide)
        exact hi.comp contDiff_fst
      · intro i X z
        rfl
      · intro i
        exact memLp_lift ((hv i).continuous.memLp t)
      · intro i k
        simpa only [Df i k t] using memLp_lift ((hd i k).memLp t)
      · intro i k l
        simpa only [DDf] using memLp_lift ((hdd i k l).memLp t)
    · intro i
      exact (hv i).continuous.cylinderL2 T
    · intro i k
      simpa only [Df] using (hd i k).cylinderL2 T
    · intro i k l
      simpa only [DDf] using (hdd i k l).cylinderL2 T
  · intro T hT
    choose G dG hc hdc hr hdr hder using fun i => (hv i).cylinderC1 T
    refine ⟨fun t i => G i t, fun t i => dG i t, hc, hdc, ?_, ?_, ?_⟩
    · intro t ht i
      exact hr i t ht
    · intro t ht i
      exact hdr i t ht
    · intro t ht i
      exact hder i t ht
  · intro T hT
    have hz : continuousL2On (fun _ _ => 0) T :=
      ⟨fun _ => 0, continuousOn_const, fun t ht => Lp.coeFn_zero ..⟩
    refine ⟨?_, hz, ?_⟩
    · intro t ht
      refine ⟨contDiff_const, fun _ _ => rfl, MemLp.zero, ?_⟩
      intro k
      rw [Dz]
      exact MemLp.zero
    · intro i
      simpa only [Dz] using hz
  · intro t ht x i
    have hh : Differentiable ℝ (fun s => v s x.1 i) :=
      ((hs i).comp (contDiff_id.prodMk contDiff_const :
        ContDiff ℝ ∞ (fun s : ℝ => (s, x.1)))).differentiable (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)
    exact (hh t).differentiableWithinAt.hasDerivWithinAt
  · intro T hT i
    exact ((hs i).continuous.comp pull).continuousOn
  · intro T hT i
    apply ((JointCalculus.contDiff_dAlong (1, 0) (hs i)).continuous.comp pull).continuousOn.congr
    intro q hq
    exact JointCalculus.timeD_eq (hs i) hq.1.1 q.2.1
  · intro T hT i k
    have hh := ((contDiff_horizontalD (hs i) k).continuous.comp pull).continuousOn (s := Icc 0 T ×ˢ univ)
    apply hh.congr
    intro q hq
    exact congrFun (Df i k q.1) q.2
  · intro T hT i k l
    have hh := ((contDiff_horizontalD (contDiff_horizontalD (hs i) k) l).continuous.comp pull).continuousOn (s := Icc 0 T ×ˢ univ)
    apply hh.congr
    intro q hq
    exact second_D_lift_eq (hs i) k l q.1 q.2
  · intro T hT
    exact continuousOn_const
  · intro T hT i
    simpa only [Dz] using
      (continuousOn_const : ContinuousOn (fun _ : ℝ × Space => (0 : ℝ)) (Icc 0 T ×ˢ univ))
  · intro T hT
    choose B hB hb using fun i => (hv i).continuous.bounded hT.le
    choose C hC hc using fun i k => (hd i k).bounded hT.le
    have hc0 (i : Fin 3) : 0 ≤ ∑ k, C i k := Finset.sum_nonneg fun k _ => hC i k
    have htotal (i : Fin 3) : B i + ∑ k, C i k ≤ ∑ j, (B j + ∑ k, C j k) :=
      Finset.single_le_sum (fun j _ => add_nonneg (hB j) (hc0 j)) (Finset.mem_univ i)
    refine ⟨∑ i, (B i + ∑ k, C i k),
      Finset.sum_nonneg (fun i _ => add_nonneg (hB i) (hc0 i)), ?_, ?_⟩
    · intro t ht x i
      exact (hb i t ht x.1).trans ((le_add_of_nonneg_right (hc0 i)).trans (htotal i))
    · intro t ht x i k
      rw [Df i k t]
      have hk : C i k ≤ ∑ j, C i j := Finset.single_le_sum (fun j _ => hC i j) (Finset.mem_univ k)
      exact (hc i k t ht x.1).trans (hk.trans ((le_add_of_nonneg_left (hB i)).trans (htotal i)))

end VelocityDetection.Cylinder
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_GateBounds
attribute [-instance] _root_.OAI.VelocityDetection.TailSpace.Jets.instCompleteSpaceSubtypeDataMemSubmoduleRealCompatibleJets _root_.OAI.VelocityDetection.TailSpace.Jets.instNormedAddCommGroupSubtypeDataMemSubmoduleRealCompatibleJets _root_.OAI.VelocityDetection.TailSpace.Jets.instNormedSpaceRealSubtypeDataMemSubmoduleCompatibleJets _root_.OAI.VelocityDetection.TailSpace.instCompleteSpaceSubtypeProdZeroAtInftyContinuousMapCoordRealAEEqFunVolumeMemAddSubgroupLpOfNatENNRealSubmoduleCompatible
attribute [-simp] _root_.OAI.VelocityDetection.Cylinder.join_split _root_.OAI.VelocityDetection.Effective.Recipe.eval_window _root_.OAI.VelocityDetection.HeatKernels.integral_kernel _root_.OAI.VelocityDetection.HeatKernels.integral_normal _root_.OAI.VelocityDetection.HeatKernels.normal_two_neg _root_.OAI.VelocityDetection.JointCalculus.horizontalLinear_apply _root_.OAI.VelocityDetection.JointCalculus.projection_apply _root_.OAI.VelocityDetection.MildScalar.SupportedData.curve_apply _root_.OAI.VelocityDetection.MildScalar.SupportedData.jets_value _root_.OAI.VelocityDetection.MildScalar.driftKernel_apply _root_.OAI.VelocityDetection.MildScalar.extend_lowerCurve _root_.OAI.VelocityDetection.MildScalar.lowerCurve_apply _root_.OAI.VelocityDetection.MildScalar.shortCurve_apply _root_.OAI.VelocityDetection.MildScalar.valueTailL_apply _root_.OAI.VelocityDetection.Observation.horizontal_join _root_.OAI.VelocityDetection.Observation.planeMass_lift _root_.OAI.VelocityDetection.PeriodicMild.PeriodicData.jets_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.averageL_apply _root_.OAI.VelocityDetection.PeriodicSpace.Jets.average_zero_scale _root_.OAI.VelocityDetection.PeriodicSpace.Jets.differentiate_average _root_.OAI.VelocityDetection.PeriodicSpace.Jets.differentiate_translate _root_.OAI.VelocityDetection.PeriodicSpace.Jets.evaluate_apply _root_.OAI.VelocityDetection.PeriodicSpace.Jets.glue_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_smul _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_zero _root_.OAI.VelocityDetection.PeriodicSpace.Jets.norm_translate _root_.OAI.VelocityDetection.PeriodicSpace.Jets.restrict_ofPeriodicCurve _root_.OAI.VelocityDetection.PeriodicSpace.Jets.restrict_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_entry _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_zero _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofPeriodicCurve _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofSmoothPeriodic _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofValue _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_product _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_smul _root_.OAI.VelocityDetection.PeriodicSpace.Jets.wordPartial_cons _root_.OAI.VelocityDetection.PeriodicSpace.Jets.wordPartial_nil _root_.OAI.VelocityDetection.PeriodicSpace.cover_add _root_.OAI.VelocityDetection.PeriodicSpace.cover_sub _root_.OAI.VelocityDetection.PeriodicSpace.cover_zero _root_.OAI.VelocityDetection.PeriodicSpace.mul_apply _root_.OAI.VelocityDetection.PeriodicSpace.norm_realLift _root_.OAI.VelocityDetection.PeriodicSpace.norm_translate _root_.OAI.VelocityDetection.PeriodicSpace.realLift_add _root_.OAI.VelocityDetection.PeriodicSpace.realLift_apply _root_.OAI.VelocityDetection.PeriodicSpace.realLift_neg _root_.OAI.VelocityDetection.PeriodicSpace.realLift_ofPeriodic _root_.OAI.VelocityDetection.PeriodicSpace.realLift_smul _root_.OAI.VelocityDetection.PeriodicSpace.realLift_sub _root_.OAI.VelocityDetection.PeriodicSpace.realLift_zero _root_.OAI.VelocityDetection.PeriodicSpace.translate_add _root_.OAI.VelocityDetection.PeriodicSpace.translate_apply _root_.OAI.VelocityDetection.PeriodicSpace.translate_zero _root_.OAI.VelocityDetection.Periodization.lattice_add _root_.OAI.VelocityDetection.Periodization.lattice_zero _root_.OAI.VelocityDetection.RoutingArray.driftData_scalar _root_.OAI.VelocityDetection.SmoothProfiles.impulseData_scalar _root_.OAI.VelocityDetection.TailSpace.Jets.averageL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.average_zero_scale _root_.OAI.VelocityDetection.TailSpace.Jets.differentiateL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_average _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_entry _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_heat _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_translate _root_.OAI.VelocityDetection.TailSpace.Jets.entry_ofSmoothCompact _root_.OAI.VelocityDetection.TailSpace.Jets.evaluate_apply _root_.OAI.VelocityDetection.TailSpace.Jets.glue_value _root_.OAI.VelocityDetection.TailSpace.Jets.gradient_add _root_.OAI.VelocityDetection.TailSpace.Jets.gradient_smul _root_.OAI.VelocityDetection.TailSpace.Jets.gradient_zero _root_.OAI.VelocityDetection.TailSpace.Jets.heatExtension_of_nonneg _root_.OAI.VelocityDetection.TailSpace.Jets.heat_zero _root_.OAI.VelocityDetection.TailSpace.Jets.laplaceL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.laplace_heat _root_.OAI.VelocityDetection.TailSpace.Jets.norm_translate _root_.OAI.VelocityDetection.TailSpace.Jets.productL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.restrictL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_entry _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_product _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_restrict _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_value _root_.OAI.VelocityDetection.TailSpace.Jets.translate_add _root_.OAI.VelocityDetection.TailSpace.Jets.translate_entry _root_.OAI.VelocityDetection.TailSpace.Jets.translate_value _root_.OAI.VelocityDetection.TailSpace.Jets.translate_zero _root_.OAI.VelocityDetection.TailSpace.Jets.value_add _root_.OAI.VelocityDetection.TailSpace.Jets.value_ofSmoothCompact _root_.OAI.VelocityDetection.TailSpace.Jets.value_ofSupportedCurve _root_.OAI.VelocityDetection.TailSpace.Jets.value_ofValue _root_.OAI.VelocityDetection.TailSpace.Jets.value_product _root_.OAI.VelocityDetection.TailSpace.Jets.value_smul _root_.OAI.VelocityDetection.TailSpace.Jets.wordPartial_cons _root_.OAI.VelocityDetection.TailSpace.Jets.wordPartial_nil _root_.OAI.VelocityDetection.TailSpace.eval_apply _root_.OAI.VelocityDetection.TailSpace.mul_apply _root_.OAI.VelocityDetection.TailSpace.norm_translate _root_.OAI.VelocityDetection.TailSpace.ofCompact_apply _root_.OAI.VelocityDetection.TailSpace.toC0_apply _root_.OAI.VelocityDetection.TailSpace.toL1_apply _root_.OAI.VelocityDetection.TailSpace.translate_add _root_.OAI.VelocityDetection.TailSpace.translate_apply _root_.OAI.VelocityDetection.TailSpace.translate_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection.TranslationGates
open scoped BigOperators Topology ContDiff
open Set Function Filter
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ContDiff
open scoped Topology ContDiff BigOperators
open UniformDerivatives

theorem compactSupport_window : HasCompactSupport window := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc : IsCompact (Icc (-3 : ℝ) 3))
  intro s hs
  have h : |s| < 3 := lt_of_not_ge (fun h => hs (window_zero_outside h))
  exact ⟨(abs_lt.mp h).1.le, (abs_lt.mp h).2.le⟩

theorem compactSupport_windowD : HasCompactSupport windowD := by
  rw [← deriv_window]
  exact compactSupport_window.deriv

theorem compactSupport_moment {f : ℝ → ℝ} (hf : HasCompactSupport f) :
    HasCompactSupport (moment f) := hf.mul_left

theorem field_zero_shape (R : ℝ) (c G X : Coord 2) :
    field R c G X 0 =
      (window ((X 0 - c 0) / R) *
        (window ((X 1 - c 1) / R) + moment windowD ((X 1 - c 1) / R))) * G 0 -
      (moment window ((X 0 - c 0) / R) * windowD ((X 1 - c 1) / R)) * G 1 := by
  rw [field_apply_zero]
  simp only [moment, div_eq_mul_inv]
  ring

theorem field_one_shape (R : ℝ) (c G X : Coord 2) :
    field R c G X 1 =
      ((window ((X 0 - c 0) / R) + moment windowD ((X 0 - c 0) / R)) *
        window ((X 1 - c 1) / R)) * G 1 -
      (windowD ((X 0 - c 0) / R) * moment window ((X 1 - c 1) / R)) * G 0 := by
  rw [field_apply_one]
  simp only [moment, div_eq_mul_inv]
  ring

theorem bounded_movingField {I : Type*} (R : I → ℝ) (hR : ∀ a, 1 ≤ R a)
    (c : I → ℝ → Coord 2) (hc : ∀ a, ContDiff ℝ ∞ (c a))
    (hcB : ∀ i, Positive (fun a t => c a t i)) (i : Fin 2) :
    Bounded (fun a (q : ℝ × Coord 2) => field (R a) (c a q.1) (deriv (c a) q.1) q.2 i) := by
  let z (j : Fin 2) (a : I) (q : ℝ × Coord 2) := (q.2 j - c a q.1 j) / R a
  let v (j : Fin 2) (a : I) (q : ℝ × Coord 2) := deriv (c a) q.1 j
  have hcs (j : Fin 2) (a : I) : ContDiff ℝ ∞ (fun t => c a t j) :=
    (contDiff_apply ℝ ℝ j).comp (hc a)
  have hzs (j : Fin 2) (a : I) : ContDiff ℝ ∞ (z j a) := by
    dsimp [z]
    exact ((contDiff_apply ℝ ℝ j).comp contDiff_snd |>.sub
      ((hcs j a).comp contDiff_fst)).div_const _
  have hvs (j : Fin 2) (a : I) : ContDiff ℝ ∞ (v j a) :=
    (contDiff_apply ℝ ℝ j).comp
      (((contDiff_infty_iff_deriv.mp (hc a)).2).comp contDiff_fst)
  have hzb (j : Fin 2) : Positive (z j) := by
    let L : (ℝ × Coord 2) →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj j).comp (ContinuousLinearMap.snd ℝ ℝ (Coord 2))
    have hLj : ∀ a : I, ContDiff ℝ ∞ (fun q : ℝ × Coord 2 => q.2 j) := fun _ => L.contDiff
    exact ((Positive.linear (I := I) L).sub hLj
      (fun a => (hcs j a).comp contDiff_fst)
      ((hcB j).precomp (hcs j) (ContinuousLinearMap.fst ℝ ℝ (Coord 2))
        (ContinuousLinearMap.norm_fst_le _ _ _))).div (fun a => (hLj a).sub
          ((hcs j a).comp contDiff_fst)) R hR
  have hvb (j : Fin 2) : Bounded (v j) := by
    have h := ((hcB j).deriv).precomp (fun a => (contDiff_infty_iff_deriv.mp (hcs j a)).2)
      (ContinuousLinearMap.fst ℝ ℝ (Coord 2)) (ContinuousLinearMap.norm_fst_le _ _ _)
    have heq : v j = fun a (q : ℝ × Coord 2) => deriv (fun t => c a t j) q.1 := by
      funext a q
      dsimp [v]
      rw [deriv_pi (fun k => (hcs k a).differentiable (by simp) q.1)]
    rwa [heq]
  have hp (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) (j : Fin 2) :
      Bounded (fun a q => ψ (z j a q)) :=
    (compact (I := I) hψ hψc).comp (fun _ => hψ) (hzs j) (hzb j)
  have hW (j : Fin 2) := hp window contDiff_window compactSupport_window j
  have hD (j : Fin 2) := hp windowD contDiff_windowD compactSupport_windowD j
  have hM (j : Fin 2) := hp (moment window) (contDiff_moment contDiff_window)
    (compactSupport_moment compactSupport_window) j
  have hMD (j : Fin 2) := hp (moment windowD) (contDiff_moment contDiff_windowD)
    (compactSupport_moment compactSupport_windowD) j
  have hsW (j : Fin 2) (a : I) := contDiff_window.comp (hzs j a)
  have hsD (j : Fin 2) (a : I) := contDiff_windowD.comp (hzs j a)
  have hsM (j : Fin 2) (a : I) := (contDiff_moment contDiff_window).comp (hzs j a)
  have hsMD (j : Fin 2) (a : I) := (contDiff_moment contDiff_windowD).comp (hzs j a)
  fin_cases i
  · change Bounded (fun a (q : ℝ × Coord 2) =>
      field (R a) (c a q.1) (deriv (c a) q.1) q.2 0)
    simp_rw [field_zero_shape]
    exact ((hW 0).mul (hsW 0) (fun a => (hsW 1 a).add (hsMD 1 a))
      ((hW 1).add (hsW 1) (hsMD 1) (hMD 1)) |>.mul
        (fun a => (hsW 0 a).mul ((hsW 1 a).add (hsMD 1 a))) (hvs 0) (hvb 0)).sub
      (fun a => ((hsW 0 a).mul ((hsW 1 a).add (hsMD 1 a))).mul (hvs 0 a))
      (fun a => ((hsM 0 a).mul (hsD 1 a)).mul (hvs 1 a))
      (((hM 0).mul (hsM 0) (hsD 1) (hD 1)).mul
        (fun a => (hsM 0 a).mul (hsD 1 a)) (hvs 1) (hvb 1))
  · change Bounded (fun a (q : ℝ × Coord 2) =>
      field (R a) (c a q.1) (deriv (c a) q.1) q.2 1)
    simp_rw [field_one_shape]
    exact (((hW 0).add (hsW 0) (hsMD 0) (hMD 0)).mul
      (fun a => (hsW 0 a).add (hsMD 0 a)) (hsW 1) (hW 1) |>.mul
        (fun a => ((hsW 0 a).add (hsMD 0 a)).mul (hsW 1 a)) (hvs 1) (hvb 1)).sub
      (fun a => (((hsW 0 a).add (hsMD 0 a)).mul (hsW 1 a)).mul (hvs 1 a))
      (fun a => ((hsD 0 a).mul (hsM 1 a)).mul (hvs 0 a))
      (((hD 0).mul (hsD 0) (hsM 1) (hM 1)).mul
        (fun a => (hsD 0 a).mul (hsM 1 a)) (hvs 0) (hvb 0))

end VelocityDetection.TranslationGates
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_HeatKernelsContDiffKernel
attribute [-instance] _root_.OAI.VelocityDetection.TailSpace.Jets.instCompleteSpaceSubtypeDataMemSubmoduleRealCompatibleJets _root_.OAI.VelocityDetection.TailSpace.Jets.instNormedAddCommGroupSubtypeDataMemSubmoduleRealCompatibleJets _root_.OAI.VelocityDetection.TailSpace.Jets.instNormedSpaceRealSubtypeDataMemSubmoduleCompatibleJets _root_.OAI.VelocityDetection.TailSpace.instCompleteSpaceSubtypeProdZeroAtInftyContinuousMapCoordRealAEEqFunVolumeMemAddSubgroupLpOfNatENNRealSubmoduleCompatible
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection.HeatKernels
open scoped BigOperators Topology ContDiff
open Set Function Filter
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ContDiff
open scoped Topology ContDiff BigOperators
open scoped Topology ContDiff ZeroAtInfty
open scoped Topology ContDiff ZeroAtInfty BigOperators
open ProbabilityTheory SpatialCalculus

theorem contDiff_kernel (ν t : ℝ) : ContDiff ℝ ∞ (kernel ν t) := by
  unfold kernel
  fun_prop

end VelocityDetection.HeatKernels
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_HeatKernelsNormalEqKernel
attribute [-instance] _root_.OAI.VelocityDetection.TailSpace.Jets.instCompleteSpaceSubtypeDataMemSubmoduleRealCompatibleJets _root_.OAI.VelocityDetection.TailSpace.Jets.instNormedAddCommGroupSubtypeDataMemSubmoduleRealCompatibleJets _root_.OAI.VelocityDetection.TailSpace.Jets.instNormedSpaceRealSubtypeDataMemSubmoduleCompatibleJets _root_.OAI.VelocityDetection.TailSpace.instCompleteSpaceSubtypeProdZeroAtInftyContinuousMapCoordRealAEEqFunVolumeMemAddSubgroupLpOfNatENNRealSubmoduleCompatible
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection.HeatKernels
open scoped BigOperators Topology ContDiff
open Set Function Filter
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ContDiff
open scoped Topology ContDiff BigOperators
open scoped Topology ContDiff ZeroAtInfty
open scoped Topology ContDiff ZeroAtInfty BigOperators
open scoped Topology
open SpatialCalculus

theorem normal_eq_kernel : normal 2 = kernel (1 / 2) 1 := by
  ext X
  rw [normal_two]
  simp only [kernel]
  congr 1 <;> congr 1 <;> ring

theorem contDiff_normal : ContDiff ℝ ∞ (normal 2) := by
  rw [normal_eq_kernel]
  exact contDiff_kernel _ _

theorem partialD_normal (i : Fin 2) (X : Coord 2) :
    partialD i (normal 2) X = -momentKernel i X := by
  rw [normal_eq_kernel, partialD_kernel]
  simp only [momentKernel, normal_eq_kernel]
  ring_nf

end VelocityDetection.HeatKernels
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_TapeCodes
attribute [-instance] _root_.OAI.VelocityDetection.History.instFintypeActive
attribute [-simp] _root_.OAI.VelocityDetection.Effective.ArrayRecipe.eval_path _root_.OAI.VelocityDetection.Effective.ArrayRecipe.eval_sign _root_.OAI.VelocityDetection.Effective.ChartRecipe.cast_radius _root_.OAI.VelocityDetection.Effective.ChartRecipe.cast_scale _root_.OAI.VelocityDetection.Effective.ChartRecipe.cast_targetHeight _root_.OAI.VelocityDetection.Effective.ChartRecipe.eval_clock _root_.OAI.VelocityDetection.Effective.ChartRecipe.eval_duration _root_.OAI.VelocityDetection.Effective.ChartRecipe.eval_initial _root_.OAI.VelocityDetection.Effective.ChartRecipe.eval_localTime _root_.OAI.VelocityDetection.Effective.ChartRecipe.eval_path _root_.OAI.VelocityDetection.Effective.ChartRecipe.eval_weight _root_.OAI.VelocityDetection.History.config_activeOf _root_.OAI.VelocityDetection.History.next_tape _root_.OAI.VelocityDetection.History.orbit_succ _root_.OAI.VelocityDetection.History.orbit_tape _root_.OAI.VelocityDetection.History.orbit_zero _root_.OAI.VelocityDetection.HistoryRouting.abs_sign _root_.OAI.VelocityDetection.Prelude.applyRule_embed _root_.OAI.VelocityDetection.Prelude.table_cast _root_.OAI.VelocityDetection.Prelude.table_last
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection.TapeCodes
open scoped BigOperators Topology ContDiff
open Set Function Filter
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ContDiff
open scoped Topology ContDiff BigOperators
open scoped Topology ContDiff ZeroAtInfty
open scoped Topology ContDiff ZeroAtInfty BigOperators
open scoped Topology
open Turing Stacks
variable {b N : ℕ} [NeZero b] [NeZero N]

theorem half_head_tail (w : ListBlank (Fin b)) :
    half w = w.head.val + b * half w.tail := by
  conv_lhs => rw [← ListBlank.cons_head_tail w, half_cons]

omit [NeZero N] in
theorem apply_rule (q q' : Fin N) (T : Tape (Fin b)) (s : TM0.Stmt (Fin b)) :
    Stacks.applyRule (rule T.head q' s) (tape q T) =
      tape q' (match s with | .move d => T.move d | .write a => T.write a) := by
  cases T with | mk a L R =>
    have hd : (a.val + b * half R) / b = half R := by
      rw [Nat.add_mul_div_left _ _ (NeZero.pos b), Nat.div_eq_of_lt a.isLt, zero_add]
    cases s with
    | move d =>
      cases d
      · simp only [rule, Stacks.applyRule, Stacks.update, tape, Tape.right₀, Tape.move,
          half_cons, half_mod, half_div, hd]
        congr 1
        ring
      · simp only [rule, Stacks.applyRule, Stacks.update, tape, Tape.right₀, Tape.move,
          half_cons, hd]
        congr 1
        · omega
        · exact half_head_tail R
    | write a' =>
      simp only [rule, Stacks.applyRule, Stacks.update, Stacks.replace_digit,
        tape, Tape.right₀, Tape.write, half_cons, hd]
      congr 1
      omega

theorem lookup_config (M : TM0.Machine (Fin b) (Fin N)) (c : TM0.Cfg (Fin b) (Fin N)) :
    Stacks.lookup (NeZero.pos b) (table M) (config c) = table M c.q c.Tape.head := by
  unfold Stacks.lookup config
  have hh : (⟨(tape c.q c.Tape).rightStack % b, Nat.mod_lt _ (NeZero.pos b)⟩ : Fin b) =
      c.Tape.head := Fin.ext (tape_read c.q c.Tape)
  rw [hh]
  rfl

theorem step_config (M : TM0.Machine (Fin b) (Fin N)) (c : TM0.Cfg (Fin b) (Fin N)) :
    partialStep M (config c) = (TM0.step M c).map config := by
  rw [partialStep, lookup_config]
  cases h : M c.q c.Tape.head with
  | none => simp [table, TM0.step, h]
  | some p =>
    rcases p with ⟨q', s⟩
    simp only [table, TM0.step, h, Option.map_some]
    congr 1
    dsimp only [config]
    cases s <;> exact apply_rule c.q q' c.Tape _

theorem respects (M : TM0.Machine (Fin b) (Fin N)) :
    StateTransition.Respects (TM0.step M) (partialStep M) (fun c d => config c = d) := by
  apply StateTransition.fun_respects.mpr
  intro c
  cases h : TM0.step M c with
  | none =>
    change partialStep M (config c) = none
    rw [step_config, h, Option.map_none]
  | some d =>
    change StateTransition.Reaches₁ (partialStep M) (config c) (config d)
    exact Relation.TransGen.single (by rw [step_config, h]; rfl)

theorem eval_dom_iff (M : TM0.Machine (Fin b) (Fin N)) (w : List (Fin b)) :
    (StateTransition.eval (partialStep M) (initial w)).Dom ↔ (TM0.eval M w).Dom := by
  simpa only [config_init, TM0.eval, Part.map_Dom] using
    (StateTransition.tr_eval_dom (respects M) (a₁ := TM0.init w) rfl)

end VelocityDetection.TapeCodes
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_JointCalculusHorizontalLinear
attribute [-instance] _root_.OAI.VelocityDetection.TailSpace.Jets.instCompleteSpaceSubtypeDataMemSubmoduleRealCompatibleJets _root_.OAI.VelocityDetection.TailSpace.Jets.instNormedAddCommGroupSubtypeDataMemSubmoduleRealCompatibleJets _root_.OAI.VelocityDetection.TailSpace.Jets.instNormedSpaceRealSubtypeDataMemSubmoduleCompatibleJets _root_.OAI.VelocityDetection.TailSpace.instCompleteSpaceSubtypeProdZeroAtInftyContinuousMapCoordRealAEEqFunVolumeMemAddSubgroupLpOfNatENNRealSubmoduleCompatible
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection.JointCalculus
open scoped BigOperators Topology ContDiff
open Set Function Filter
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ContDiff
open scoped Topology ContDiff BigOperators

theorem bounded_lift {a : ℝ × Coord 2 → Coord 2} {g : ℝ × Coord 2 → ℝ}
    (ha : ContDiff ℝ ∞ a) (hg : ContDiff ℝ ∞ g)
    (hab : ∀ i, UniformDerivatives.Bounded (fun _ : Unit => fun q => a q i))
    (hgb : UniformDerivatives.Bounded (fun _ : Unit => g)) :
    UniformDerivatives.Bounded (fun _ : Unit => lift a g) := by
  apply UniformDerivatives.Bounded.pi
  · intro _ i
    exact (contDiff_apply ℝ ℝ i).comp (contDiff_lift ha hg)
  · intro i
    have hab' (j : Fin 2) := (hab j).comp (fun _ => (contDiff_apply ℝ ℝ j).comp ha)
      (fun _ => projection.contDiff) (UniformDerivatives.Positive.linear projection)
    have hgb' := hgb.comp (fun _ => hg) (fun _ => projection.contDiff)
      (UniformDerivatives.Positive.linear projection)
    fin_cases i
    · exact hab' 0
    · exact hab' 1
    · exact hgb'

end VelocityDetection.JointCalculus
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_UniformDerivativesNormSumLeSparse
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection.UniformDerivatives
open scoped BigOperators Topology ContDiff
open Set Function Filter
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ContDiff
open scoped Topology ContDiff BigOperators

theorem norm_sum_le_sparse {ι V : Type*} [NormedAddCommGroup V]
    (s : Finset ι) (v : ι → V) {C : ℝ} (hC : 0 ≤ C)
    (hv : ∀ i ∈ s, ‖v i‖ ≤ C)
    (hd : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → v i = 0 ∨ v j = 0) :
    ‖∑ i ∈ s, v i‖ ≤ C := by
  classical
  by_cases h : ∃ i ∈ s, v i ≠ 0
  · obtain ⟨i, hi, hvi⟩ := h
    rw [Finset.sum_eq_single i]
    · exact hv i hi
    · intro j hj hji
      exact (hd i hi j hj hji.symm).resolve_left hvi
    · exact fun h => (h hi).elim
  · have hz : ∀ i ∈ s, v i = 0 := by simpa using h
    rw [Finset.sum_eq_zero hz, norm_zero]
    exact hC

end VelocityDetection.UniformDerivatives
end

noncomputable section
namespace VelocityDetection.UniformDerivatives
open scoped BigOperators Topology ContDiff
open Set Function Filter
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ContDiff
open scoped Topology ContDiff BigOperators
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem jet_zero_before {f : ℝ × E → F} (hf : ContDiff ℝ ∞ f) {a : ℝ}
    (hz : ∀ t ≤ a, ∀ X, f (t, X) = 0) (n : ℕ) {t : ℝ} (ht : t ≤ a) (X : E) :
    iteratedFDeriv ℝ n f (t, X) = 0 := by
  have heq : EqOn (fun t => iteratedFDeriv ℝ n f (t, X)) (fun _ => 0) (Iio a) := by
    intro s hs
    have hev : f =ᶠ[𝓝 (s, X)] 0 := by
      filter_upwards [(isOpen_lt continuous_fst continuous_const).mem_nhds hs] with q hq
      exact hz q.1 hq.le q.2
    simpa using (hev.iteratedFDeriv ℝ n).eq_of_nhds
  have hcont : Continuous (fun t => iteratedFDeriv ℝ n f (t, X)) :=
    (hf.continuous_iteratedFDeriv (by exact_mod_cast le_top)).comp
      (continuous_id.prodMk continuous_const)
  exact heq.closure hcont continuous_const (by simpa only [closure_Iio, mem_Iic] using ht)

theorem jet_zero_after {f : ℝ × E → F} (hf : ContDiff ℝ ∞ f) {a : ℝ}
    (hz : ∀ t, a ≤ t → ∀ X, f (t, X) = 0) (n : ℕ) {t : ℝ} (ht : a ≤ t) (X : E) :
    iteratedFDeriv ℝ n f (t, X) = 0 := by
  have heq : EqOn (fun t => iteratedFDeriv ℝ n f (t, X)) (fun _ => 0) (Ioi a) := by
    intro s hs
    have hev : f =ᶠ[𝓝 (s, X)] 0 := by
      filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds hs] with q hq
      exact hz q.1 hq.le q.2
    simpa using (hev.iteratedFDeriv ℝ n).eq_of_nhds
  have hcont : Continuous (fun t => iteratedFDeriv ℝ n f (t, X)) :=
    (hf.continuous_iteratedFDeriv (by exact_mod_cast le_top)).comp
      (continuous_id.prodMk continuous_const)
  exact heq.closure hcont continuous_const (by simpa only [closure_Ioi, mem_Ici] using ht)

end VelocityDetection.UniformDerivatives
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_RoutingArray
attribute [-instance] _root_.OAI.VelocityDetection.TailSpace.Jets.instCompleteSpaceSubtypeDataMemSubmoduleRealCompatibleJets _root_.OAI.VelocityDetection.TailSpace.Jets.instNormedAddCommGroupSubtypeDataMemSubmoduleRealCompatibleJets _root_.OAI.VelocityDetection.TailSpace.Jets.instNormedSpaceRealSubtypeDataMemSubmoduleCompatibleJets _root_.OAI.VelocityDetection.TailSpace.instCompleteSpaceSubtypeProdZeroAtInftyContinuousMapCoordRealAEEqFunVolumeMemAddSubgroupLpOfNatENNRealSubmoduleCompatible
attribute [-simp] _root_.OAI.VelocityDetection.Cylinder.join_split _root_.OAI.VelocityDetection.Effective.ArrayRecipe.eval_duration _root_.OAI.VelocityDetection.Effective.ArrayRecipe.eval_initialCode _root_.OAI.VelocityDetection.Effective.ArrayRecipe.eval_path _root_.OAI.VelocityDetection.Effective.ArrayRecipe.eval_radius _root_.OAI.VelocityDetection.Effective.ArrayRecipe.eval_spacing _root_.OAI.VelocityDetection.Effective.ArrayRecipe.eval_start _root_.OAI.VelocityDetection.Effective.Recipe.eval_center _root_.OAI.VelocityDetection.HeatKernels.integral_kernel _root_.OAI.VelocityDetection.HeatKernels.integral_normal _root_.OAI.VelocityDetection.HeatKernels.normal_two_neg _root_.OAI.VelocityDetection.MildScalar.SupportedData.curve_apply _root_.OAI.VelocityDetection.MildScalar.SupportedData.jets_value _root_.OAI.VelocityDetection.MildScalar.driftKernel_apply _root_.OAI.VelocityDetection.MildScalar.extend_lowerCurve _root_.OAI.VelocityDetection.MildScalar.lowerCurve_apply _root_.OAI.VelocityDetection.MildScalar.shortCurve_apply _root_.OAI.VelocityDetection.MildScalar.valueTailL_apply _root_.OAI.VelocityDetection.Observation.horizontal_join _root_.OAI.VelocityDetection.Observation.planeMass_lift _root_.OAI.VelocityDetection.PeriodicMild.PeriodicData.jets_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.averageL_apply _root_.OAI.VelocityDetection.PeriodicSpace.Jets.average_zero_scale _root_.OAI.VelocityDetection.PeriodicSpace.Jets.differentiate_average _root_.OAI.VelocityDetection.PeriodicSpace.Jets.differentiate_translate _root_.OAI.VelocityDetection.PeriodicSpace.Jets.evaluate_apply _root_.OAI.VelocityDetection.PeriodicSpace.Jets.glue_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_smul _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_zero _root_.OAI.VelocityDetection.PeriodicSpace.Jets.norm_translate _root_.OAI.VelocityDetection.PeriodicSpace.Jets.restrict_ofPeriodicCurve _root_.OAI.VelocityDetection.PeriodicSpace.Jets.restrict_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_entry _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_zero _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofPeriodicCurve _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofSmoothPeriodic _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofValue _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_product _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_smul _root_.OAI.VelocityDetection.PeriodicSpace.Jets.wordPartial_cons _root_.OAI.VelocityDetection.PeriodicSpace.Jets.wordPartial_nil _root_.OAI.VelocityDetection.PeriodicSpace.cover_add _root_.OAI.VelocityDetection.PeriodicSpace.cover_sub _root_.OAI.VelocityDetection.PeriodicSpace.cover_zero _root_.OAI.VelocityDetection.PeriodicSpace.mul_apply _root_.OAI.VelocityDetection.PeriodicSpace.norm_realLift _root_.OAI.VelocityDetection.PeriodicSpace.norm_translate _root_.OAI.VelocityDetection.PeriodicSpace.realLift_add _root_.OAI.VelocityDetection.PeriodicSpace.realLift_apply _root_.OAI.VelocityDetection.PeriodicSpace.realLift_neg _root_.OAI.VelocityDetection.PeriodicSpace.realLift_ofPeriodic _root_.OAI.VelocityDetection.PeriodicSpace.realLift_smul _root_.OAI.VelocityDetection.PeriodicSpace.realLift_sub _root_.OAI.VelocityDetection.PeriodicSpace.realLift_zero _root_.OAI.VelocityDetection.PeriodicSpace.translate_add _root_.OAI.VelocityDetection.PeriodicSpace.translate_apply _root_.OAI.VelocityDetection.PeriodicSpace.translate_zero _root_.OAI.VelocityDetection.Periodization.lattice_add _root_.OAI.VelocityDetection.Periodization.lattice_zero _root_.OAI.VelocityDetection.RoutingArray.driftData_scalar _root_.OAI.VelocityDetection.SmoothProfiles.impulseData_scalar _root_.OAI.VelocityDetection.TailSpace.Jets.averageL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.average_zero_scale _root_.OAI.VelocityDetection.TailSpace.Jets.differentiateL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_average _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_entry _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_heat _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_translate _root_.OAI.VelocityDetection.TailSpace.Jets.entry_ofSmoothCompact _root_.OAI.VelocityDetection.TailSpace.Jets.evaluate_apply _root_.OAI.VelocityDetection.TailSpace.Jets.glue_value _root_.OAI.VelocityDetection.TailSpace.Jets.gradient_add _root_.OAI.VelocityDetection.TailSpace.Jets.gradient_smul _root_.OAI.VelocityDetection.TailSpace.Jets.gradient_zero _root_.OAI.VelocityDetection.TailSpace.Jets.heatExtension_of_nonneg _root_.OAI.VelocityDetection.TailSpace.Jets.heat_zero _root_.OAI.VelocityDetection.TailSpace.Jets.laplaceL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.laplace_heat _root_.OAI.VelocityDetection.TailSpace.Jets.norm_translate _root_.OAI.VelocityDetection.TailSpace.Jets.productL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.restrictL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_entry _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_product _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_restrict _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_value _root_.OAI.VelocityDetection.TailSpace.Jets.translate_add _root_.OAI.VelocityDetection.TailSpace.Jets.translate_entry _root_.OAI.VelocityDetection.TailSpace.Jets.translate_value _root_.OAI.VelocityDetection.TailSpace.Jets.translate_zero _root_.OAI.VelocityDetection.TailSpace.Jets.value_add _root_.OAI.VelocityDetection.TailSpace.Jets.value_ofSmoothCompact _root_.OAI.VelocityDetection.TailSpace.Jets.value_ofSupportedCurve _root_.OAI.VelocityDetection.TailSpace.Jets.value_ofValue _root_.OAI.VelocityDetection.TailSpace.Jets.value_product _root_.OAI.VelocityDetection.TailSpace.Jets.value_smul _root_.OAI.VelocityDetection.TailSpace.Jets.wordPartial_cons _root_.OAI.VelocityDetection.TailSpace.Jets.wordPartial_nil _root_.OAI.VelocityDetection.TailSpace.eval_apply _root_.OAI.VelocityDetection.TailSpace.mul_apply _root_.OAI.VelocityDetection.TailSpace.norm_translate _root_.OAI.VelocityDetection.TailSpace.ofCompact_apply _root_.OAI.VelocityDetection.TailSpace.toC0_apply _root_.OAI.VelocityDetection.TailSpace.toL1_apply _root_.OAI.VelocityDetection.TailSpace.translate_add _root_.OAI.VelocityDetection.TailSpace.translate_apply _root_.OAI.VelocityDetection.TailSpace.translate_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection.RoutingArray
open scoped BigOperators Topology ContDiff
open Set Function Filter
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ContDiff
open scoped Topology ContDiff BigOperators
open scoped Topology ContDiff ZeroAtInfty
open scoped Topology ContDiff ZeroAtInfty BigOperators
open scoped Topology
open scoped Topology ContDiff BigOperators ZeroAtInfty
open Expanding UniformDerivatives JointCalculus SmoothProfiles
variable (A : RoutingData) (ν : ℝ)

theorem divergence_stage (n : ℕ) (t : ℝ) (X : Coord 2) :
    divergence (stage A ν n) t X = 0 := by
  change divergence (fun t X => ∑ c : A.Instruction n,
    TranslationGates.field (radius ν A.K A.D n)
      (path A ν n c t) (deriv (path A ν n c) t) X) t X = 0
  rw [SpatialCalculus.divergence_sum]
  · apply Finset.sum_eq_zero
    intro c _
    exact TranslationGates.divergence_field (radius ν A.K A.D n)
      (path A ν n c t) (deriv (path A ν n c) t) X
  · intro c _ s
    exact TranslationGates.contDiff_field _ _ _

theorem stage_zero_after (hν : 0 < ν) (n : ℕ) {t : ℝ}
    (ht : startTime ν A.K A.D (n + 1) ≤ t) (X : Coord 2) :
    stage A ν n t X = 0 := by
  apply Finset.sum_eq_zero
  intro c _
  change CenterPaths.gate _ _ _ _ _ _ _ _ t X = 0
  exact CenterPaths.gate_zero_after
    (lt_of_lt_of_le (by norm_num) (duration_ge_one hν A.K_nonneg A.D_ge_one n))
    _ _ _ _ _ _ _ ht X

theorem field_eq_stage (hν : 0 < ν) (n : ℕ) {t : ℝ}
    (ht : t ∈ Icc (startTime ν A.K A.D n) (startTime ν A.K A.D (n + 1)))
    (X : Coord 2) : field A ν t X = stage A ν n t X := by
  apply tsum_eq_single n
  intro k hk
  have hm := (startTime_strictMono hν A.K_nonneg A.D_ge_one).monotone
  rcases lt_or_gt_of_ne hk with h | h
  · exact stage_zero_after A ν hν k ((hm (by omega)).trans ht.1) X
  · exact stage_zero_before A ν hν k (ht.2.trans (hm (by omega))) X

theorem divergence_field (hν : 0 < ν) (t : ℝ) (X : Coord 2) :
    divergence (field A ν) t X = 0 := by
  obtain ⟨Q, hQ⟩ := exists_nat_gt t
  have heq := funext (field_eq_finite A ν hν hQ)
  rw [SpatialCalculus.divergence_congr_at
    (v := fun s X => ∑ n ∈ Finset.range Q, stage A ν n s X) t X heq]
  have hs (n : ℕ) (_ : n ∈ Finset.range Q) (s : ℝ) :
      ContDiff ℝ ∞ (stage A ν n s) :=
    SpatialCalculus.contDiff_slice (contDiff_stage A ν n) s
  exact (SpatialCalculus.divergence_sum (Finset.range Q) (stage A ν) hs t X).trans
    (by simp only [divergence_stage, Finset.sum_const_zero])

theorem paths_separated (hν : 0 < ν)
    (n : ℕ)
    (c d : A.Instruction n) (hcd : c ≠ d) (t : ℝ) :
    ∃ i : Fin 2, 16 * radius ν A.K A.D n ≤
      |path A ν n c t i - path A ν n d t i| := by
  exact CenterPaths.separated (spacing_pos hν A.K_nonneg A.D_ge_one n).le
    (spacing_next_ge hν A.K_nonneg A.D_ge_one n) _ _ _ _ t
    ((A.source_injective n).ne hcd) ((A.target_injective n).ne hcd)

theorem stage_plateau (hν : 0 < ν)
    (n : ℕ)
    (c : A.Instruction n) (t : ℝ) (X : Coord 2)
    (hX : ∀ i, |X i - path A ν n c t i| ≤ radius ν A.K A.D n) :
    stage A ν n t X = deriv (path A ν n c) t := by
  apply TranslationGates.array_plateau
    (lt_of_lt_of_le (by norm_num) (radius_ge_one hν A.K_nonneg A.D_ge_one n))
    (fun d => path A ν n d t)
    (fun d => deriv (path A ν n d) t)
    (fun d _ e _ h => paths_separated A ν hν n d e h t)
    (Finset.mem_univ c) X hX

theorem field_plateau (hν : 0 < ν)
    (n : ℕ)
    (c : A.Instruction n) {t : ℝ}
    (ht : t ∈ Icc (startTime ν A.K A.D n) (startTime ν A.K A.D (n + 1)))
    (X : Coord 2)
    (hX : ∀ i, |X i - path A ν n c t i| ≤ radius ν A.K A.D n) :
    field A ν t X = deriv (path A ν n c) t := by
  rw [field_eq_stage A ν hν n ht]
  exact stage_plateau A ν hν n c t X hX

theorem path_negative (hν : 0 < ν) (n : ℕ)
    (c : A.Instruction n)
    (hc : A.sign n c = -1) (t : ℝ) :
    path A ν n c t 1 ≤ -spacing ν A.K A.D n := by
  unfold path
  rw [hc]
  exact CenterPaths.negative_height (spacing_pos hν A.K_nonneg A.D_ge_one n).le
    (spacing_next_ge hν A.K_nonneg A.D_ge_one n) _ _ _ _ _

theorem path_coordinate_bounds (hν : 0 < ν) (n : ℕ)
    (c : A.Instruction n) :
    |spacing ν A.K A.D n| ≤ duration ν A.K A.D n ∧
    |spacing ν A.K A.D n * A.source n c| ≤ duration ν A.K A.D n ∧
    |spacing ν A.K A.D (n + 1) * A.target n c| ≤ duration ν A.K A.D n ∧
    |CenterPaths.privateRow (spacing ν A.K A.D n) (A.source n c)| ≤
      duration ν A.K A.D n ∧
    |A.sign n c * spacing ν A.K A.D (n + 1)| ≤
      duration ν A.K A.D n := by
  apply Expanding.path_coordinate_bounds hν A.K_nonneg A.D_ge_one n
  · exact A.source_count n c
  · exact A.target_count n c
  · exact (A.abs_sign n c).le

theorem path_derivative_bounds (hν : 0 < ν) (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (c : A.Instruction n) (t : ℝ) (i : Fin 2),
      |iteratedDeriv (j + 1) (fun s => path A ν n c s i) t| ≤
        C / duration ν A.K A.D n ^ j := by
  obtain ⟨C, hC, hc⟩ := CenterPaths.center_derivative_bound j
  refine ⟨C, hC, ?_⟩
  intro n c t i
  obtain ⟨hS, hSk, hSl, hY, hσ⟩ := path_coordinate_bounds A ν hν n c
  exact hc _ _ _ _ _ _ _
    (lt_of_lt_of_le (by norm_num) (duration_ge_one hν A.K_nonneg A.D_ge_one n))
    hS hSk hSl hY hσ t i

theorem gates_uniformly_bounded (hν : 0 < ν) (i : Fin 2) :
    Bounded (fun (a : (n : ℕ) × A.Instruction n) q =>
      gate A ν a.1 a.2 q i) := by
  unfold gate
  refine TranslationGates.bounded_movingField
    (I := (n : ℕ) × A.Instruction n)
    (fun a => radius ν A.K A.D a.1)
    (fun a => radius_ge_one hν A.K_nonneg A.D_ge_one a.1)
    (fun a => path A ν a.1 a.2)
    (fun a => contDiff_path A ν a.1 a.2) ?_ i
  intro j n hn
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  obtain ⟨C, hC, hc⟩ := path_derivative_bounds A ν hν n
  refine ⟨C, hC, fun a t => ?_⟩
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
  exact (hc a.1 a.2 t j).trans
    (div_le_self hC (one_le_pow₀ (duration_ge_one hν A.K_nonneg A.D_ge_one a.1)))

theorem gate_jet_zero_outside (hν : 0 < ν) (n d : ℕ)
    (c : A.Instruction n) (q : ℝ × Coord 2) (i : Fin 2)
    (hq : ∃ j, 3 * radius ν A.K A.D n <
      |q.2 j - path A ν n c q.1 j|) :
    iteratedFDeriv ℝ d (fun q => gate A ν n c q i) q = 0 := by
  obtain ⟨j, hj⟩ := hq
  have hcont : Continuous (fun p : ℝ × Coord 2 =>
      |p.2 j - path A ν n c p.1 j|) :=
    ((continuous_apply j).comp continuous_snd |>.sub
      ((continuous_apply j).comp ((contDiff_path A ν n c).continuous.comp
        continuous_fst))).abs
  have heq : (fun p => gate A ν n c p i) =ᶠ[𝓝 q] 0 := by
    filter_upwards [(isOpen_lt continuous_const hcont).mem_nhds hj] with p hp
    have h := TranslationGates.field_zero_outside
      (lt_of_lt_of_le zero_lt_one (radius_ge_one hν A.K_nonneg A.D_ge_one n))
      (path A ν n c p.1) (deriv (path A ν n c) p.1) p.2 ⟨j, hp.le⟩
    exact congrFun h i
  simpa using (heq.iteratedFDeriv ℝ d).eq_of_nhds

theorem gate_jets_disjoint (hν : 0 < ν)
    (n d : ℕ)
    (c e : A.Instruction n) (hce : c ≠ e) (q : ℝ × Coord 2) (i : Fin 2) :
    iteratedFDeriv ℝ d (fun q => gate A ν n c q i) q = 0 ∨
      iteratedFDeriv ℝ d (fun q => gate A ν n e q i) q = 0 := by
  obtain ⟨j, hj⟩ := paths_separated A ν hν n c e hce q.1
  have hR : 0 < radius ν A.K A.D n :=
    lt_of_lt_of_le zero_lt_one (radius_ge_one hν A.K_nonneg A.D_ge_one n)
  by_cases hc : 3 * radius ν A.K A.D n <
      |q.2 j - path A ν n c q.1 j|
  · exact Or.inl (gate_jet_zero_outside A ν hν n d c q i ⟨j, hc⟩)
  · right
    apply gate_jet_zero_outside A ν hν n d e q i
    refine ⟨j, ?_⟩
    have htri : |path A ν n c q.1 j - path A ν n e q.1 j| ≤
        |q.2 j - path A ν n c q.1 j| +
          |q.2 j - path A ν n e q.1 j| := by
      simpa only [abs_sub_comm (path A ν n c q.1 j) (q.2 j)]
        using abs_sub_le (path A ν n c q.1 j) (q.2 j)
          (path A ν n e q.1 j)
    linarith

theorem stages_uniformly_bounded (hν : 0 < ν)
    (i : Fin 2) :
    Bounded (fun n (q : ℝ × Coord 2) => stage A ν n q.1 q.2 i) := by
  intro d
  obtain ⟨C, hC, hc⟩ := gates_uniformly_bounded A ν hν i d
  refine ⟨C, hC, fun n q => ?_⟩
  have heq : (fun q : ℝ × Coord 2 => stage A ν n q.1 q.2 i) =
      ∑ c : A.Instruction n, fun q => gate A ν n c q i := by
    ext q
    simp only [stage, gate, Finset.sum_apply]
  change ‖iteratedFDeriv ℝ d (fun q : ℝ × Coord 2 => stage A ν n q.1 q.2 i) q‖ ≤ C
  rw [heq, iteratedFDeriv_sum_apply]
  · apply norm_sum_le_sparse _ _ hC
    · intro c _
      exact hc ⟨n, c⟩ q
    · intro c _ e _ hce
      exact gate_jets_disjoint A ν hν n d c e hce q i
  · intro c _
    exact (contDiff_infty.mp ((contDiff_apply ℝ ℝ i).comp
      (contDiff_gate A ν n c)) d).contDiffAt

theorem stage_jet_zero_before (hν : 0 < ν) (n d : ℕ) (q : ℝ × Coord 2) (i : Fin 2)
    (hq : q.1 ≤ startTime ν A.K A.D n) :
    iteratedFDeriv ℝ d (fun q => stage A ν n q.1 q.2 i) q = 0 := by
  exact jet_zero_before ((contDiff_apply ℝ ℝ i).comp (contDiff_stage A ν n))
    (fun t ht X => congrFun (stage_zero_before A ν hν n ht X) i) d hq q.2

theorem stage_jet_zero_after (hν : 0 < ν) (n d : ℕ) (q : ℝ × Coord 2) (i : Fin 2)
    (hq : startTime ν A.K A.D (n + 1) ≤ q.1) :
    iteratedFDeriv ℝ d (fun q => stage A ν n q.1 q.2 i) q = 0 := by
  exact jet_zero_after ((contDiff_apply ℝ ℝ i).comp (contDiff_stage A ν n))
    (fun t ht X => congrFun (stage_zero_after A ν hν n ht X) i) d hq q.2

theorem stage_jets_disjoint (hν : 0 < ν) (n k d : ℕ) (hnk : n ≠ k) (q : ℝ × Coord 2) (i : Fin 2) :
    iteratedFDeriv ℝ d (fun q => stage A ν n q.1 q.2 i) q = 0 ∨
      iteratedFDeriv ℝ d (fun q => stage A ν k q.1 q.2 i) q = 0 := by
  wlog hnk' : n < k generalizing n k
  · exact (this k n hnk.symm (by omega)).symm
  by_cases hq : q.1 ≤ startTime ν A.K A.D k
  · exact Or.inr (stage_jet_zero_before A ν hν k d q i hq)
  · left
    apply stage_jet_zero_after A ν hν n d q i
    have hm := (startTime_strictMono hν A.K_nonneg A.D_ge_one).monotone (show n + 1 ≤ k by omega)
    linarith

theorem field_uniformly_bounded (hν : 0 < ν)
    (i : Fin 2) :
    Bounded (fun _ : Unit => fun q : ℝ × Coord 2 => field A ν q.1 q.2 i) := by
  intro d
  obtain ⟨C, hC, hc⟩ := stages_uniformly_bounded A ν hν i d
  refine ⟨C, hC, fun _ q => ?_⟩
  obtain ⟨Q, hQ⟩ := exists_nat_gt q.1
  have heq : (fun q : ℝ × Coord 2 => field A ν q.1 q.2 i) =ᶠ[𝓝 q]
      ∑ n ∈ Finset.range Q, fun q => stage A ν n q.1 q.2 i := by
    filter_upwards [(isOpen_lt continuous_fst continuous_const).mem_nhds hQ] with p hp
    simpa only [Finset.sum_apply] using congrFun (field_eq_finite A ν hν hp p.2) i
  rw [(heq.iteratedFDeriv ℝ d).eq_of_nhds, iteratedFDeriv_sum_apply]
  · apply norm_sum_le_sparse _ _ hC
    · intro n _
      exact hc n q
    · intro n _ k _ hnk
      exact stage_jets_disjoint A ν hν n k d hnk q i
  · intro n _
    exact (contDiff_infty.mp ((contDiff_apply ℝ ℝ i).comp
      (contDiff_stage A ν n)) d).contDiffAt

theorem force_uniformly_bounded (hν : 0 < ν)
    (p : Coord 2) :
    Bounded (fun _ : Unit => uncurry (force A ν p)) := by
  apply bounded_lift (contDiff_residual ν (contDiff_field A ν hν))
    (contDiff_impulse p)
  · exact Bounded.residual ν (contDiff_field A ν hν)
      (field_uniformly_bounded A ν hν)
  · exact compact (contDiff_impulse p) (compactSupport_impulse p)

theorem force_vertical_independent (p : Coord 2) (t : ℝ) (X : Coord 3) (z : ℝ) :
    force A ν p t (update X 2 z) = force A ν p t X := by
  simp only [force, lift, projection_apply, horizontal_update_two]

theorem force_eq_triangular (hν : 0 < ν) (p : Coord 2) {t : ℝ} (ht : 0 ≤ t) (X : Coord 3) :
    force A ν p t X =
      triangularForce ν (field A ν) (impulse p) t X := by
  simp only [force, lift, projection_apply,
    residual_eq_horizontalResidual ν (a := field A ν) (contDiff_field A ν hν) ht,
    triangularForce, liftVelocity, uncurry_apply_pair]

end VelocityDetection.RoutingArray
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_JointCalculusTimeDEqDeriv
attribute [-instance] _root_.OAI.VelocityDetection.TailSpace.Jets.instCompleteSpaceSubtypeDataMemSubmoduleRealCompatibleJets _root_.OAI.VelocityDetection.TailSpace.Jets.instNormedAddCommGroupSubtypeDataMemSubmoduleRealCompatibleJets _root_.OAI.VelocityDetection.TailSpace.Jets.instNormedSpaceRealSubtypeDataMemSubmoduleCompatibleJets _root_.OAI.VelocityDetection.TailSpace.instCompleteSpaceSubtypeProdZeroAtInftyContinuousMapCoordRealAEEqFunVolumeMemAddSubgroupLpOfNatENNRealSubmoduleCompatible
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection.JointCalculus
open scoped BigOperators Topology ContDiff
open Set Function Filter
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ContDiff
open scoped Topology ContDiff BigOperators
open scoped Topology ContDiff ZeroAtInfty

theorem timeD_eq_deriv {f : ScalarField 2} {t : ℝ} (ht : 0 ≤ t) (X : Coord 2)
    (hf : DifferentiableAt ℝ (uncurry f) (t, X)) :
    timeD f t X = deriv (fun s => f s X) t := by
  exact (hf.comp t (differentiableAt_id.prodMk (differentiableAt_const X))).derivWithin
    (uniqueDiffOn_Ici 0 t ht)

end VelocityDetection.JointCalculus
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_TailSpaceToC0
attribute [-instance] _root_.OAI.VelocityDetection.PeriodicSpace.Jets.instNormedAddCommGroupSubtypeDataMemSubmoduleRealCompatibleJets _root_.OAI.VelocityDetection.TailSpace.Jets.instCompleteSpaceSubtypeDataMemSubmoduleRealCompatibleJets _root_.OAI.VelocityDetection.TailSpace.Jets.instNormedAddCommGroupSubtypeDataMemSubmoduleRealCompatibleJets _root_.OAI.VelocityDetection.TailSpace.Jets.instNormedSpaceRealSubtypeDataMemSubmoduleCompatibleJets
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection.TailSpace
open scoped BigOperators Topology ContDiff
open Set Function Filter
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ContDiff
open scoped Topology ContDiff BigOperators
open scoped Topology ContDiff ZeroAtInfty

theorem ContinuousTails.C0_rep {f : ScalarField 2} (hf : ContinuousTails f) :
    ∃ F : ℝ → C₀(Coord 2, ℝ), ContinuousOn F (Ici 0) ∧ ∀ t X, F t X = f t X := by
  obtain ⟨F, hc, hr⟩ := hf
  exact ⟨fun t => toC0 2 (F t), (toC0 2).continuous.comp_continuousOn hc, hr⟩

theorem C1Tails.L1_rep {f : ScalarField 2} (hf : C1Tails f) :
    ∃ F dF : ℝ → Lp ℝ 1 (volume : Measure (Coord 2)),
      ContinuousOn F (Ici 0) ∧ ContinuousOn dF (Ici 0) ∧
      (∀ t, (fun X => F t X) =ᵐ[volume] f t) ∧
      (∀ t ≥ 0, (fun X => dF t X) =ᵐ[volume] timeD f t) ∧
      (∀ t ≥ 0, HasDerivWithinAt F (dF t) (Ici 0) t) := by
  obtain ⟨F, dF, hc, hdc, hr, hd⟩ := hf
  refine ⟨fun t => toL1 2 (F t), fun t => toL1 2 (dF t),
    (toL1 2).continuous.comp_continuousOn hc,
    (toL1 2).continuous.comp_continuousOn hdc, ?_, ?_, ?_⟩
  · intro t
    have hh : (fun X => (F t).val.2 X) =ᵐ[volume] (fun X => (F t).val.1 X) := (F t).property
    simpa only [toL1_apply, hr] using hh
  · intro t ht
    have hh : (fun X => (dF t).val.2 X) =ᵐ[volume] (fun X => (dF t).val.1 X) := (dF t).property
    have hv (X : Coord 2) : (dF t).val.1 X = timeD f t X := by
      have he := hasDerivWithinAt_eval (hd t ht) X
      simp only [hr] at he
      exact (he.derivWithin (uniqueDiffOn_Ici 0 t ht)).symm
    simpa only [toL1_apply, hv] using hh
  · intro t ht
    exact HasFDerivAt.comp_hasDerivWithinAt (𝕜 := ℝ) (F := compatible 2)
      (E := Lp ℝ 1 (volume : Measure (Coord 2))) t
      ((toL1 2).hasFDerivAt (x := F t)) (hd t ht)

end VelocityDetection.TailSpace
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_TailJets
attribute [-instance] _root_.OAI.VelocityDetection.PeriodicSpace.Jets.instCompleteSpaceSubtypeDataMemSubmoduleRealCompatibleJets _root_.OAI.VelocityDetection.PeriodicSpace.Jets.instNormedAddCommGroupSubtypeDataMemSubmoduleRealCompatibleJets
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection.TailSpace.Jets
open scoped BigOperators Topology ContDiff
open Set Function Filter
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ContDiff
open scoped Topology ContDiff BigOperators
open scoped Topology ContDiff ZeroAtInfty
open scoped Topology ContDiff ZeroAtInfty BigOperators

theorem contDiff_entry {n a : ℕ} (J : compatibleJets n a) (r k : ℕ)
    (hkr : k + r ≤ a) (w : Fin k → Fin n) :
    ContDiff ℝ r (fun X => (entry J k (by omega) w).val.1 X) := by
  induction r generalizing k with
  | zero =>
    rw [Nat.cast_zero, contDiff_zero]
    convert (entry J k (by omega) w).val.1.continuous using 1
    all_goals try with_reducible_and_instances rfl
  | succ r ih =>
    have hka : k < a := by omega
    rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_hasFDerivAt]
    refine ⟨gradient J.val ⟨k, hka⟩ w, ?_, entry_hasFDerivAt J k hka w⟩
    apply ContDiff.sum
    intro i _
    have hh := ih (k + 1) (by omega) (Fin.cons i w)
    exact hh.smul contDiff_const

theorem contDiff_value {n a : ℕ} (J : compatibleJets n a) : ContDiff ℝ a (value J) :=
  contDiff_entry J a 0 (by omega) Fin.elim0

end VelocityDetection.TailSpace.Jets
end

noncomputable section
namespace VelocityDetection.TailSpace.Jets
open scoped BigOperators Topology ContDiff
open Set Function Filter
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ContDiff
open scoped Topology ContDiff BigOperators
open scoped Topology ContDiff ZeroAtInfty
open scoped Topology ContDiff ZeroAtInfty BigOperators

theorem value_average {n a : ℕ} {k : Coord n → ℝ} (hk : Integrable k)
    (s : ℝ) (J : compatibleJets n a) (X : Coord n) :
    value (average k s J) X = ∫ Y, k Y * value J (X + s • Y) := by
  have hh := (evaluate (a := a) X).integral_comp_comm (integrable_average hk s J)
  simpa only [evaluate_apply, map_smul, translate_value, smul_eq_mul, average] using hh.symm

end VelocityDetection.TailSpace.Jets
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_TailSpaceIntegrableCompatible
attribute [-simp] _root_.OAI.VelocityDetection.HeatKernels.normal_two_neg _root_.OAI.VelocityDetection.JointCalculus.horizontalLinear_apply _root_.OAI.VelocityDetection.JointCalculus.projection_apply _root_.OAI.VelocityDetection.MildScalar.SupportedData.curve_apply _root_.OAI.VelocityDetection.MildScalar.SupportedData.jets_value _root_.OAI.VelocityDetection.MildScalar.driftKernel_apply _root_.OAI.VelocityDetection.MildScalar.extend_lowerCurve _root_.OAI.VelocityDetection.MildScalar.lowerCurve_apply _root_.OAI.VelocityDetection.MildScalar.shortCurve_apply _root_.OAI.VelocityDetection.MildScalar.valueTailL_apply _root_.OAI.VelocityDetection.Observation.horizontal_join _root_.OAI.VelocityDetection.Observation.planeMass_lift _root_.OAI.VelocityDetection.PeriodicMild.PeriodicData.jets_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.averageL_apply _root_.OAI.VelocityDetection.PeriodicSpace.Jets.average_zero_scale _root_.OAI.VelocityDetection.PeriodicSpace.Jets.differentiate_average _root_.OAI.VelocityDetection.PeriodicSpace.Jets.differentiate_translate _root_.OAI.VelocityDetection.PeriodicSpace.Jets.evaluate_apply _root_.OAI.VelocityDetection.PeriodicSpace.Jets.glue_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_smul _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_zero _root_.OAI.VelocityDetection.PeriodicSpace.Jets.norm_translate _root_.OAI.VelocityDetection.PeriodicSpace.Jets.restrict_ofPeriodicCurve _root_.OAI.VelocityDetection.PeriodicSpace.Jets.restrict_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_entry _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_zero _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofPeriodicCurve _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofSmoothPeriodic _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofValue _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_product _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_smul _root_.OAI.VelocityDetection.PeriodicSpace.Jets.wordPartial_cons _root_.OAI.VelocityDetection.PeriodicSpace.Jets.wordPartial_nil _root_.OAI.VelocityDetection.PeriodicSpace.cover_add _root_.OAI.VelocityDetection.PeriodicSpace.cover_sub _root_.OAI.VelocityDetection.PeriodicSpace.cover_zero _root_.OAI.VelocityDetection.PeriodicSpace.mul_apply _root_.OAI.VelocityDetection.PeriodicSpace.norm_realLift _root_.OAI.VelocityDetection.PeriodicSpace.norm_translate _root_.OAI.VelocityDetection.PeriodicSpace.realLift_add _root_.OAI.VelocityDetection.PeriodicSpace.realLift_apply _root_.OAI.VelocityDetection.PeriodicSpace.realLift_neg _root_.OAI.VelocityDetection.PeriodicSpace.realLift_ofPeriodic _root_.OAI.VelocityDetection.PeriodicSpace.realLift_smul _root_.OAI.VelocityDetection.PeriodicSpace.realLift_sub _root_.OAI.VelocityDetection.PeriodicSpace.realLift_zero _root_.OAI.VelocityDetection.PeriodicSpace.translate_add _root_.OAI.VelocityDetection.PeriodicSpace.translate_apply _root_.OAI.VelocityDetection.PeriodicSpace.translate_zero _root_.OAI.VelocityDetection.Periodization.lattice_add _root_.OAI.VelocityDetection.Periodization.lattice_zero _root_.OAI.VelocityDetection.RoutingArray.driftData_scalar _root_.OAI.VelocityDetection.SmoothProfiles.impulseData_scalar _root_.OAI.VelocityDetection.TailSpace.Jets.differentiateL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_average _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_heat _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_translate _root_.OAI.VelocityDetection.TailSpace.Jets.entry_ofSmoothCompact _root_.OAI.VelocityDetection.TailSpace.Jets.heatExtension_of_nonneg _root_.OAI.VelocityDetection.TailSpace.Jets.laplaceL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.laplace_heat _root_.OAI.VelocityDetection.TailSpace.Jets.restrictL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_product _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_restrict _root_.OAI.VelocityDetection.TailSpace.Jets.value_ofSmoothCompact _root_.OAI.VelocityDetection.TailSpace.Jets.value_ofSupportedCurve
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection.TailSpace.Jets
open scoped BigOperators Topology ContDiff
open Set Function Filter
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ContDiff
open scoped Topology ContDiff BigOperators
open scoped Topology ContDiff ZeroAtInfty
open scoped Topology ContDiff ZeroAtInfty BigOperators
open scoped Topology

theorem value_differentiate {n a : ℕ} (i : Fin n) (J : compatibleJets n (a + 1)) :
    value (differentiate i J) = SpatialCalculus.partialD i (value J) := by
  change (fun X => (entry J 1 (by omega) (Fin.snoc Fin.elim0 i)).val.1 X) = _
  rw [entry_eq_wordPartial]
  simp [wordPartial, show Fin.snoc (α := fun _ => Fin n) Fin.elim0 i 0 = i by
    change Fin.snoc (α := fun _ => Fin n) Fin.elim0 i (Fin.last 0) = i
    exact Fin.snoc_last _ _]

end VelocityDetection.TailSpace.Jets
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_TailSpaceContDiffPartialDInfty
attribute [-instance] _root_.OAI.VelocityDetection.PeriodicSpace.Jets.instNormedAddCommGroupSubtypeDataMemSubmoduleRealCompatibleJets
attribute [-simp] _root_.OAI.VelocityDetection.HeatKernels.normal_two_neg _root_.OAI.VelocityDetection.JointCalculus.horizontalLinear_apply _root_.OAI.VelocityDetection.JointCalculus.projection_apply _root_.OAI.VelocityDetection.MildScalar.SupportedData.curve_apply _root_.OAI.VelocityDetection.MildScalar.SupportedData.jets_value _root_.OAI.VelocityDetection.MildScalar.driftKernel_apply _root_.OAI.VelocityDetection.MildScalar.extend_lowerCurve _root_.OAI.VelocityDetection.MildScalar.lowerCurve_apply _root_.OAI.VelocityDetection.MildScalar.shortCurve_apply _root_.OAI.VelocityDetection.MildScalar.valueTailL_apply _root_.OAI.VelocityDetection.Observation.horizontal_join _root_.OAI.VelocityDetection.Observation.planeMass_lift _root_.OAI.VelocityDetection.PeriodicMild.PeriodicData.jets_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.averageL_apply _root_.OAI.VelocityDetection.PeriodicSpace.Jets.average_zero_scale _root_.OAI.VelocityDetection.PeriodicSpace.Jets.differentiate_average _root_.OAI.VelocityDetection.PeriodicSpace.Jets.differentiate_translate _root_.OAI.VelocityDetection.PeriodicSpace.Jets.evaluate_apply _root_.OAI.VelocityDetection.PeriodicSpace.Jets.glue_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_smul _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_zero _root_.OAI.VelocityDetection.PeriodicSpace.Jets.norm_translate _root_.OAI.VelocityDetection.PeriodicSpace.Jets.restrict_ofPeriodicCurve _root_.OAI.VelocityDetection.PeriodicSpace.Jets.restrict_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_entry _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_zero _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofPeriodicCurve _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofSmoothPeriodic _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofValue _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_product _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_smul _root_.OAI.VelocityDetection.PeriodicSpace.Jets.wordPartial_cons _root_.OAI.VelocityDetection.PeriodicSpace.Jets.wordPartial_nil _root_.OAI.VelocityDetection.PeriodicSpace.cover_add _root_.OAI.VelocityDetection.PeriodicSpace.cover_sub _root_.OAI.VelocityDetection.PeriodicSpace.cover_zero _root_.OAI.VelocityDetection.PeriodicSpace.mul_apply _root_.OAI.VelocityDetection.PeriodicSpace.norm_realLift _root_.OAI.VelocityDetection.PeriodicSpace.norm_translate _root_.OAI.VelocityDetection.PeriodicSpace.realLift_add _root_.OAI.VelocityDetection.PeriodicSpace.realLift_apply _root_.OAI.VelocityDetection.PeriodicSpace.realLift_neg _root_.OAI.VelocityDetection.PeriodicSpace.realLift_ofPeriodic _root_.OAI.VelocityDetection.PeriodicSpace.realLift_smul _root_.OAI.VelocityDetection.PeriodicSpace.realLift_sub _root_.OAI.VelocityDetection.PeriodicSpace.realLift_zero _root_.OAI.VelocityDetection.PeriodicSpace.translate_add _root_.OAI.VelocityDetection.PeriodicSpace.translate_apply _root_.OAI.VelocityDetection.PeriodicSpace.translate_zero _root_.OAI.VelocityDetection.Periodization.lattice_add _root_.OAI.VelocityDetection.Periodization.lattice_zero _root_.OAI.VelocityDetection.RoutingArray.driftData_scalar _root_.OAI.VelocityDetection.SmoothProfiles.impulseData_scalar _root_.OAI.VelocityDetection.TailSpace.Jets.differentiateL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_average _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_heat _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_translate _root_.OAI.VelocityDetection.TailSpace.Jets.heatExtension_of_nonneg _root_.OAI.VelocityDetection.TailSpace.Jets.laplaceL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.laplace_heat _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_restrict
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection.TailSpace.Jets
open scoped BigOperators Topology ContDiff
open Set Function Filter
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ContDiff
open scoped Topology ContDiff BigOperators
open scoped Topology ContDiff ZeroAtInfty
open scoped Topology ContDiff ZeroAtInfty BigOperators
open scoped Topology
open SpatialCalculus

theorem restrict_ofSupportedCurve {a b : ℕ} (hab : a ≤ b) {f : ScalarField 2}
    (hf : ContDiff ℝ ∞ (uncurry f)) (hs : LocalHorizontalSupport f) (t : ℝ) :
    restrict hab (ofSupportedCurve b hf hs t) = ofSupportedCurve a hf hs t := by
  apply value_injective
  rfl

end VelocityDetection.TailSpace.Jets
end

noncomputable section
namespace VelocityDetection.TailSpace.Jets
open scoped BigOperators Topology ContDiff
open Set Function Filter
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ContDiff
open scoped Topology ContDiff BigOperators
open scoped Topology ContDiff ZeroAtInfty
open scoped Topology ContDiff ZeroAtInfty BigOperators
open scoped Topology

@[simp] theorem restrict_average {n a b : ℕ} (hab : a ≤ b) {k : Coord n → ℝ}
    (hk : Integrable k) (s : ℝ) (J : compatibleJets n b) :
    restrict hab (average k s J) = average k s (restrict hab J) := by
  apply value_injective
  ext X
  simp only [restrict_value, value_average hk]

@[simp] theorem restrict_heat {a b : ℕ} (hab : a ≤ b) (ν t : ℝ)
    (J : compatibleJets 2 b) : restrict hab (heat ν t J) = heat ν t (restrict hab J) := by
  exact restrict_average hab (HeatKernels.integrable_normal 2) _ J

@[simp] theorem restrict_heatGradient {a b : ℕ} (hab : a ≤ b) (ν t : ℝ)
    (i : Fin 2) (J : compatibleJets 2 b) :
    restrict hab (heatGradient ν t i J) = heatGradient ν t i (restrict hab J) := by
  change restrictL hab ((-(Real.sqrt (2 * ν * t))⁻¹) •
    average (HeatKernels.momentKernel i) (-Real.sqrt (2 * ν * t)) J) = _
  rw [map_smul]
  change _ • restrict hab (average _ _ J) = _
  rw [restrict_average hab (HeatKernels.integrable_momentKernel i)]
  rfl

end VelocityDetection.TailSpace.Jets
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_WeakVolterraIntegrableCausal
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection.WeakVolterra
open scoped BigOperators Topology ContDiff
open Set Function Filter
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ContDiff
open scoped Topology ContDiff BigOperators
open scoped Topology ContDiff ZeroAtInfty
open scoped Topology ContDiff ZeroAtInfty BigOperators
open scoped Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable {T : ℝ} (hT : 0 ≤ T) (K : ℝ → ℝ → E →L[ℝ] E) (β : ℝ → ℝ)
variable (hK : ContinuousOn (fun p : ℝ × ℝ × E => K p.1 p.2.1 p.2.2) (Ioi (0 : ℝ) ×ˢ univ))
variable (hβ : IntegrableOn β (Ioc (0 : ℝ) T))
variable (hβ0 : ∀ s ∈ Ioc (0 : ℝ) T, 0 ≤ β s)
variable (hbound : ∀ s ∈ Ioc (0 : ℝ) T, ∀ r : ℝ, ∀ v : E, ‖K s r v‖ ≤ β s * ‖v‖)

include hK hβ hβ0 hbound

theorem integrable_causal (q : Curve T E) {t : ℝ} (ht : t ∈ Icc 0 T) :
    IntegrableOn (fun s => K s (t - s) (extend hT q (t - s))) (Ioc (0 : ℝ) t) := by
  have hh := (integrableOn_indicator_iff measurableSet_Iic).mp
    (integrable_raw hT K β hK hβ hβ0 hbound q t)
  simpa only [Iic_inter_Ioc_of_le ht.2] using hh

end VelocityDetection.WeakVolterra
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_MildScalarMild
attribute [-instance] _root_.OAI.VelocityDetection.PeriodicSpace.Jets.instCompleteSpaceSubtypeDataMemSubmoduleRealCompatibleJets _root_.OAI.VelocityDetection.PeriodicSpace.Jets.instNormedAddCommGroupSubtypeDataMemSubmoduleRealCompatibleJets
attribute [-simp] _root_.OAI.VelocityDetection.HeatKernels.normal_two_neg _root_.OAI.VelocityDetection.JointCalculus.horizontalLinear_apply _root_.OAI.VelocityDetection.JointCalculus.projection_apply _root_.OAI.VelocityDetection.MildScalar.SupportedData.curve_apply _root_.OAI.VelocityDetection.MildScalar.SupportedData.jets_value _root_.OAI.VelocityDetection.MildScalar.SupportedData.short_curve _root_.OAI.VelocityDetection.MildScalar.valueTailL_apply _root_.OAI.VelocityDetection.Observation.horizontal_join _root_.OAI.VelocityDetection.Observation.planeMass_lift _root_.OAI.VelocityDetection.PeriodicMild.PeriodicData.jets_value _root_.OAI.VelocityDetection.PeriodicMild.driftKernel_apply _root_.OAI.VelocityDetection.PeriodicMild.extend_lowerCurve _root_.OAI.VelocityDetection.PeriodicSpace.Jets.averageL_apply _root_.OAI.VelocityDetection.PeriodicSpace.Jets.average_zero_scale _root_.OAI.VelocityDetection.PeriodicSpace.Jets.differentiate_average _root_.OAI.VelocityDetection.PeriodicSpace.Jets.differentiate_translate _root_.OAI.VelocityDetection.PeriodicSpace.Jets.evaluate_apply _root_.OAI.VelocityDetection.PeriodicSpace.Jets.glue_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_smul _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_zero _root_.OAI.VelocityDetection.PeriodicSpace.Jets.norm_translate _root_.OAI.VelocityDetection.PeriodicSpace.Jets.restrict_ofPeriodicCurve _root_.OAI.VelocityDetection.PeriodicSpace.Jets.restrict_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_entry _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_zero _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofPeriodicCurve _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofSmoothPeriodic _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofValue _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_product _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_smul _root_.OAI.VelocityDetection.PeriodicSpace.Jets.wordPartial_cons _root_.OAI.VelocityDetection.PeriodicSpace.Jets.wordPartial_nil _root_.OAI.VelocityDetection.PeriodicSpace.cover_add _root_.OAI.VelocityDetection.PeriodicSpace.cover_sub _root_.OAI.VelocityDetection.PeriodicSpace.cover_zero _root_.OAI.VelocityDetection.PeriodicSpace.mul_apply _root_.OAI.VelocityDetection.PeriodicSpace.norm_realLift _root_.OAI.VelocityDetection.PeriodicSpace.norm_translate _root_.OAI.VelocityDetection.PeriodicSpace.realLift_add _root_.OAI.VelocityDetection.PeriodicSpace.realLift_apply _root_.OAI.VelocityDetection.PeriodicSpace.realLift_neg _root_.OAI.VelocityDetection.PeriodicSpace.realLift_ofPeriodic _root_.OAI.VelocityDetection.PeriodicSpace.realLift_smul _root_.OAI.VelocityDetection.PeriodicSpace.realLift_sub _root_.OAI.VelocityDetection.PeriodicSpace.realLift_zero _root_.OAI.VelocityDetection.PeriodicSpace.translate_add _root_.OAI.VelocityDetection.PeriodicSpace.translate_apply _root_.OAI.VelocityDetection.PeriodicSpace.translate_zero _root_.OAI.VelocityDetection.Periodization.lattice_add _root_.OAI.VelocityDetection.Periodization.lattice_zero _root_.OAI.VelocityDetection.RoutingArray.driftData_scalar _root_.OAI.VelocityDetection.SmoothProfiles.impulseData_scalar _root_.OAI.VelocityDetection.TailSpace.Jets.differentiateL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_average _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_heat _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_translate _root_.OAI.VelocityDetection.TailSpace.Jets.heatExtension_of_nonneg _root_.OAI.VelocityDetection.TailSpace.Jets.laplaceL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.laplace_heat _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_restrict
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection.MildScalar
open scoped BigOperators Topology ContDiff
open Set Function Filter
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ContDiff
open scoped Topology ContDiff BigOperators
open scoped Topology ContDiff ZeroAtInfty
open scoped Topology ContDiff ZeroAtInfty BigOperators
open scoped Topology
open TailSpace.Jets WeakVolterra
variable {T S ν : ℝ} {a b : ℕ}

theorem evolution_mild (hT : 0 ≤ T) (hν : 0 < ν) (W : Fin 2 → TimeCurve T a)
    (g : TimeCurve T a) : Mild hT ν W g (evolution hT hν W g) := by
  intro t
  have hh := (existsUnique_mild hT hν W g).exists.choose_spec t
  simpa only [sourceCurve_apply, driftKernel_apply, integral_neg, sub_eq_add_neg,
    evolution] using hh

theorem mild_unique (hT : 0 ≤ T) (hν : 0 < ν) (W : Fin 2 → TimeCurve T a)
    (g : TimeCurve T a) {q r : TimeCurve T a}
    (hq : Mild hT ν W g q) (hr : Mild hT ν W g r) : q = r := by
  apply (existsUnique_mild hT hν W g).unique
  · intro t
    simpa only [sourceCurve_apply, driftKernel_apply, integral_neg, sub_eq_add_neg] using hq t
  · intro t
    simpa only [sourceCurve_apply, driftKernel_apply, integral_neg, sub_eq_add_neg] using hr t

theorem integrableOn_source (hT : 0 ≤ T) (g : TimeCurve T a) (ν t : ℝ) :
    IntegrableOn (fun s => heat ν s (extend hT g (t - s))) (Ioc (0 : ℝ) t) := by
  have hc : Continuous (fun s : ℝ => heat ν s (extend hT g (t - s))) :=
    by
      change Continuous ((fun p : ℝ × E a => heat ν p.1 p.2) ∘
        (fun s : ℝ => (s, extend hT g (t - s))))
      apply Continuous.comp
      · exact continuous_heat_joint (a := a) ν
      · exact continuous_id.prodMk ((continuous_extend hT g).comp (continuous_const.sub continuous_id))
  exact hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self

theorem integrableOn_drift (hT : 0 ≤ T) (hν : 0 < ν)
    (W : Fin 2 → TimeCurve T a) (q : TimeCurve T a) {t : ℝ} (ht : t ∈ Icc 0 T) :
    IntegrableOn (fun s => driftKernel hT (ν := ν) W s (t - s) (extend hT q (t - s)))
      (Ioc (0 : ℝ) t) :=
  integrable_causal hT (driftKernel hT (ν := ν) W) (driftBound (ν := ν) W)
    (continuousOn_driftKernel hT hν W) (integrableOn_driftBound hT W)
    (fun s _ => driftBound_nonneg W s) (fun _ hs r J => norm_driftKernel_le hT hν W hs.1 r J) q ht

@[simp] theorem restrict_sourceCurve (hT : 0 ≤ T) (hab : a ≤ b) (g : TimeCurve T b)
    (ν : ℝ) (t : Icc (0 : ℝ) T) :
    restrict hab (sourceCurve hT (ν := ν) g t) =
      sourceCurve hT (ν := ν) (lowerCurve hab g) t := by
  simp only [sourceCurve_apply, extend_lowerCurve]
  change restrictL hab (∫ s in Ioc (0 : ℝ) t.val, heat ν s (extend hT g (t.val - s))) = _
  rw [← (restrictL hab).integral_comp_comm (integrableOn_source hT g ν t.val)]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro s _
  exact restrict_heat hab ν s _

@[simp] theorem restrict_driftKernel (hT : 0 ≤ T) (hab : a ≤ b)
    (W : Fin 2 → TimeCurve T b) (ν s r : ℝ) (J : E b) :
    restrict hab (driftKernel hT (ν := ν) W s r J) =
      driftKernel hT (ν := ν) (fun i => lowerCurve hab (W i)) s r (restrict hab J) := by
  simp only [driftKernel_apply]
  change restrictL hab (-∑ i : Fin 2, _) = _
  rw [map_neg, map_sum]
  simp only [restrictL_apply, restrict_heatGradient, restrict_product, extend_lowerCurve]

theorem lower_evolution (hT : 0 ≤ T) (hν : 0 < ν) (hab : a ≤ b)
    (W : Fin 2 → TimeCurve T b) (g : TimeCurve T b) :
    lowerCurve hab (evolution hT hν W g) =
      evolution hT hν (fun i => lowerCurve hab (W i)) (lowerCurve hab g) := by
  apply mild_unique hT hν _ _ ?_ (evolution_mild hT hν _ _)
  intro t
  let q := evolution hT hν W g
  have hh := congrArg (restrictL hab) (evolution_mild hT hν W g t)
  rw [map_add, ← (restrictL hab).integral_comp_comm (integrableOn_drift hT hν W q t.property)] at hh
  simpa only [restrictL_apply, restrict_sourceCurve, restrict_driftKernel,
    lowerCurve_apply, extend_lowerCurve] using hh

theorem extend_shortCurve (hS : 0 ≤ S) (hT : 0 ≤ T) (hST : S ≤ T)
    (q : TimeCurve T a) {r : ℝ} (hr : r ∈ Icc 0 S) :
    extend hS (shortCurve hST q) r = extend hT q r := by
  rw [extend_of_mem _ _ hr, extend_of_mem _ _ ⟨hr.1, hr.2.trans hST⟩]
  rfl

theorem short_driftKernel (hS : 0 ≤ S) (hT : 0 ≤ T) (hST : S ≤ T)
    (W : Fin 2 → TimeCurve T a) (q : TimeCurve T a) (ν s : ℝ) {r : ℝ}
    (hr : r ∈ Icc 0 S) :
    driftKernel hS (ν := ν) (fun i => shortCurve hST (W i)) s r
      (extend hS (shortCurve hST q) r) =
      driftKernel hT (ν := ν) W s r (extend hT q r) := by
  simp only [driftKernel_apply, extend_shortCurve hS hT hST _ hr]

theorem short_evolution (hS : 0 ≤ S) (hT : 0 ≤ T) (hST : S ≤ T) (hν : 0 < ν)
    (W : Fin 2 → TimeCurve T a) (g : TimeCurve T a) :
    shortCurve hST (evolution hT hν W g) =
      evolution hS hν (fun i => shortCurve hST (W i)) (shortCurve hST g) := by
  apply mild_unique hS hν _ _ ?_ (evolution_mild hS hν _ _)
  intro t
  let t' : Icc (0 : ℝ) T := ⟨t.val, t.property.1, t.property.2.trans hST⟩
  have hh := evolution_mild hT hν W g t'
  change evolution hT hν W g t' = _
  rw [hh, sourceCurve_apply, sourceCurve_apply]
  apply congrArg₂ (· + ·)
  · apply setIntegral_congr_fun measurableSet_Ioc
    intro s hs
    change heat ν s (extend hT g (t.val - s)) = heat ν s (extend hS (shortCurve hST g) (t.val - s))
    rw [extend_shortCurve hS hT hST g (show t.val - s ∈ Icc 0 S by
      constructor <;> linarith [hs.1, hs.2, t.property.2])]
  · apply setIntegral_congr_fun measurableSet_Ioc
    intro s hs
    have hr : t.val - s ∈ Icc 0 S := by
      constructor <;> linarith [hs.1, hs.2, t.property.2]
    exact (short_driftKernel hS hT hST W (evolution hT hν W g) ν s hr).symm

end VelocityDetection.MildScalar
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_MildScalarSupportedData
attribute [-instance] _root_.OAI.VelocityDetection.PeriodicSpace.Jets.instCompleteSpaceSubtypeDataMemSubmoduleRealCompatibleJets _root_.OAI.VelocityDetection.PeriodicSpace.Jets.instNormedAddCommGroupSubtypeDataMemSubmoduleRealCompatibleJets
attribute [-simp] _root_.OAI.VelocityDetection.HeatKernels.normal_two_neg _root_.OAI.VelocityDetection.JointCalculus.horizontalLinear_apply _root_.OAI.VelocityDetection.JointCalculus.projection_apply _root_.OAI.VelocityDetection.MildScalar.valueTailL_apply _root_.OAI.VelocityDetection.Observation.horizontal_join _root_.OAI.VelocityDetection.Observation.planeMass_lift _root_.OAI.VelocityDetection.PeriodicMild.PeriodicData.jets_value _root_.OAI.VelocityDetection.PeriodicMild.driftKernel_apply _root_.OAI.VelocityDetection.PeriodicMild.extend_lowerCurve _root_.OAI.VelocityDetection.PeriodicSpace.Jets.averageL_apply _root_.OAI.VelocityDetection.PeriodicSpace.Jets.average_zero_scale _root_.OAI.VelocityDetection.PeriodicSpace.Jets.differentiate_average _root_.OAI.VelocityDetection.PeriodicSpace.Jets.differentiate_translate _root_.OAI.VelocityDetection.PeriodicSpace.Jets.evaluate_apply _root_.OAI.VelocityDetection.PeriodicSpace.Jets.glue_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_smul _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_zero _root_.OAI.VelocityDetection.PeriodicSpace.Jets.norm_translate _root_.OAI.VelocityDetection.PeriodicSpace.Jets.restrict_ofPeriodicCurve _root_.OAI.VelocityDetection.PeriodicSpace.Jets.restrict_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_entry _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_zero _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofPeriodicCurve _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofSmoothPeriodic _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofValue _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_product _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_smul _root_.OAI.VelocityDetection.PeriodicSpace.Jets.wordPartial_cons _root_.OAI.VelocityDetection.PeriodicSpace.Jets.wordPartial_nil _root_.OAI.VelocityDetection.PeriodicSpace.cover_add _root_.OAI.VelocityDetection.PeriodicSpace.cover_sub _root_.OAI.VelocityDetection.PeriodicSpace.cover_zero _root_.OAI.VelocityDetection.PeriodicSpace.mul_apply _root_.OAI.VelocityDetection.PeriodicSpace.norm_realLift _root_.OAI.VelocityDetection.PeriodicSpace.norm_translate _root_.OAI.VelocityDetection.PeriodicSpace.realLift_add _root_.OAI.VelocityDetection.PeriodicSpace.realLift_apply _root_.OAI.VelocityDetection.PeriodicSpace.realLift_neg _root_.OAI.VelocityDetection.PeriodicSpace.realLift_ofPeriodic _root_.OAI.VelocityDetection.PeriodicSpace.realLift_smul _root_.OAI.VelocityDetection.PeriodicSpace.realLift_sub _root_.OAI.VelocityDetection.PeriodicSpace.realLift_zero _root_.OAI.VelocityDetection.PeriodicSpace.translate_add _root_.OAI.VelocityDetection.PeriodicSpace.translate_apply _root_.OAI.VelocityDetection.PeriodicSpace.translate_zero _root_.OAI.VelocityDetection.Periodization.lattice_add _root_.OAI.VelocityDetection.Periodization.lattice_zero _root_.OAI.VelocityDetection.RoutingArray.driftData_scalar _root_.OAI.VelocityDetection.SmoothProfiles.impulseData_scalar _root_.OAI.VelocityDetection.TailSpace.Jets.differentiateL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_average _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_heat _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_translate _root_.OAI.VelocityDetection.TailSpace.Jets.heatExtension_of_nonneg _root_.OAI.VelocityDetection.TailSpace.Jets.laplaceL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.laplace_heat _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_restrict
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection.MildScalar.SupportedData
open scoped BigOperators Topology ContDiff
open Set Function Filter
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ContDiff
open scoped Topology ContDiff BigOperators
open scoped Topology ContDiff ZeroAtInfty
open scoped Topology ContDiff ZeroAtInfty BigOperators
open scoped Topology
open TailSpace.Jets WeakVolterra

@[simp] theorem restrict_jets (d : SupportedData) {a b : ℕ} (hab : a ≤ b) (t : ℝ) :
    restrict hab (d.jets b t) = d.jets a t :=
  restrict_ofSupportedCurve hab d.smooth d.support t

@[simp] theorem lower_curve (d : SupportedData) (T : ℝ) {a b : ℕ} (hab : a ≤ b) :
    lowerCurve hab (d.curve T b) = d.curve T a := by
  apply ContinuousMap.ext
  intro t
  exact d.restrict_jets hab t.val

end VelocityDetection.MildScalar.SupportedData
end

noncomputable section
namespace VelocityDetection.MildScalar
open scoped BigOperators Topology ContDiff
open Set Function Filter
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ContDiff
open scoped Topology ContDiff BigOperators
open scoped Topology ContDiff ZeroAtInfty
open scoped Topology ContDiff ZeroAtInfty BigOperators
open scoped Topology
open TailSpace.Jets WeakVolterra
variable {ν : ℝ} (hν : 0 < ν) (W : Fin 2 → SupportedData) (g : SupportedData)

@[simp] theorem lower_finiteSolution {T : ℝ} (hT : 0 ≤ T) {a b : ℕ} (hab : a ≤ b) :
    lowerCurve hab (finiteSolution hν W g hT b) = finiteSolution hν W g hT a := by
  simp only [finiteSolution, lower_evolution, SupportedData.lower_curve]

@[simp] theorem short_finiteSolution {S T : ℝ} (hS : 0 ≤ S) (hT : 0 ≤ T)
    (hST : S ≤ T) (a : ℕ) :
    shortCurve hST (finiteSolution hν W g hT a) = finiteSolution hν W g hS a := by
  have hh := short_evolution hS hT hST hν (fun i => (W i).curve T a) (g.curve T a)
  simpa only [finiteSolution, SupportedData.short_curve] using hh

theorem finiteSolution_agree {S T t : ℝ} (hS : 0 ≤ S) (hT : 0 ≤ T)
    (htS : t ∈ Icc 0 S) (htT : t ∈ Icc 0 T) (a : ℕ) :
    finiteSolution hν W g hS a ⟨t,htS⟩ = finiteSolution hν W g hT a ⟨t,htT⟩ := by
  rcases le_total S T with hST | hTS
  · have hh := congrArg (fun q : TimeCurve S a => q ⟨t,htS⟩)
      (short_finiteSolution hν W g hS hT hST a)
    exact hh.symm
  · have hh := congrArg (fun q : TimeCurve T a => q ⟨t,htT⟩)
      (short_finiteSolution hν W g hT hS hTS a)
    exact hh

theorem globalJets_eq_finite {T t : ℝ} (hT : 0 ≤ T) (ht : t ∈ Icc 0 T) (a : ℕ) :
    globalJets hν W g a t = finiteSolution hν W g hT a ⟨t,ht⟩ := by
  have hh := finiteSolution_agree hν W g
    (show 0 ≤ max t 0 + 1 by positivity) hT
    (show max t 0 ∈ Icc 0 (max t 0 + 1) from ⟨le_max_right _ _, by linarith⟩)
    (show max t 0 ∈ Icc 0 T by simpa only [max_eq_left ht.1] using ht) a
  simpa only [globalJets, max_eq_left ht.1] using hh

@[simp] theorem restrict_globalJets {a b : ℕ} (hab : a ≤ b) (t : ℝ) :
    restrict hab (globalJets hν W g b t) = globalJets hν W g a t := by
  exact congrArg (fun q => q ⟨max t 0, le_max_right _ _, by linarith⟩)
    (lower_finiteSolution hν W g (show 0 ≤ max t 0 + 1 by positivity) hab)

theorem continuousOn_globalJets (a : ℕ) : ContinuousOn (globalJets hν W g a) (Ici (0 : ℝ)) := by
  intro t ht
  change 0 ≤ t at ht
  let T := t + 1
  have hT : 0 ≤ T := by dsimp [T] <;> linarith [ht]
  have hn : Iio T ∈ 𝓝 t := Iio_mem_nhds (by dsimp [T] <;> linarith)
  have he : globalJets hν W g a =ᶠ[𝓝[Ici (0 : ℝ)] t]
      extend hT (finiteSolution hν W g hT a) := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hn] with r hr hTr
    rw [globalJets_eq_finite hν W g hT ⟨hr, le_of_lt hTr⟩,
      extend_of_mem hT _ ⟨hr, le_of_lt hTr⟩]
  apply (continuous_extend hT (finiteSolution hν W g hT a)).continuousWithinAt.congr_of_eventuallyEq
    he ?_
  rw [globalJets_eq_finite hν W g hT ⟨ht, by dsimp [T] <;> linarith⟩,
    extend_of_mem hT _ ⟨ht, by dsimp [T] <;> linarith⟩]

theorem value_globalJets (a : ℕ) (t : ℝ) :
    value (globalJets hν W g a t) = scalar hν W g t := by
  have hh := congrArg value (restrict_globalJets hν W g (Nat.zero_le a) t)
  exact hh

theorem contDiff_scalar_space (t : ℝ) : ContDiff ℝ ∞ (scalar hν W g t) := by
  rw [contDiff_infty]
  intro a
  rw [← value_globalJets hν W g a t]
  exact contDiff_value _

end VelocityDetection.MildScalar
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_TailSpaceNormValueLe
attribute [-instance] _root_.OAI.VelocityDetection.PeriodicSpace.Jets.instNormedAddCommGroupSubtypeDataMemSubmoduleRealCompatibleJets
attribute [-simp] _root_.OAI.VelocityDetection.HeatKernels.normal_two_neg _root_.OAI.VelocityDetection.JointCalculus.horizontalLinear_apply _root_.OAI.VelocityDetection.JointCalculus.projection_apply _root_.OAI.VelocityDetection.MildScalar.SupportedData.curve_apply _root_.OAI.VelocityDetection.MildScalar.SupportedData.jets_value _root_.OAI.VelocityDetection.MildScalar.SupportedData.restrict_jets _root_.OAI.VelocityDetection.MildScalar.driftKernel_apply _root_.OAI.VelocityDetection.MildScalar.extend_lowerCurve _root_.OAI.VelocityDetection.MildScalar.lowerCurve_apply _root_.OAI.VelocityDetection.MildScalar.restrict_driftKernel _root_.OAI.VelocityDetection.MildScalar.restrict_globalJets _root_.OAI.VelocityDetection.MildScalar.restrict_sourceCurve _root_.OAI.VelocityDetection.MildScalar.shortCurve_apply _root_.OAI.VelocityDetection.MildScalar.valueTailL_apply _root_.OAI.VelocityDetection.Observation.horizontal_join _root_.OAI.VelocityDetection.Observation.planeMass_lift _root_.OAI.VelocityDetection.PeriodicMild.PeriodicData.jets_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.averageL_apply _root_.OAI.VelocityDetection.PeriodicSpace.Jets.average_zero_scale _root_.OAI.VelocityDetection.PeriodicSpace.Jets.differentiate_average _root_.OAI.VelocityDetection.PeriodicSpace.Jets.differentiate_translate _root_.OAI.VelocityDetection.PeriodicSpace.Jets.evaluate_apply _root_.OAI.VelocityDetection.PeriodicSpace.Jets.glue_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_smul _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_zero _root_.OAI.VelocityDetection.PeriodicSpace.Jets.norm_translate _root_.OAI.VelocityDetection.PeriodicSpace.Jets.restrict_ofPeriodicCurve _root_.OAI.VelocityDetection.PeriodicSpace.Jets.restrict_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_entry _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_zero _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofPeriodicCurve _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofSmoothPeriodic _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofValue _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_product _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_smul _root_.OAI.VelocityDetection.PeriodicSpace.Jets.wordPartial_cons _root_.OAI.VelocityDetection.PeriodicSpace.Jets.wordPartial_nil _root_.OAI.VelocityDetection.PeriodicSpace.cover_add _root_.OAI.VelocityDetection.PeriodicSpace.cover_sub _root_.OAI.VelocityDetection.PeriodicSpace.cover_zero _root_.OAI.VelocityDetection.PeriodicSpace.mul_apply _root_.OAI.VelocityDetection.PeriodicSpace.norm_realLift _root_.OAI.VelocityDetection.PeriodicSpace.norm_translate _root_.OAI.VelocityDetection.PeriodicSpace.realLift_add _root_.OAI.VelocityDetection.PeriodicSpace.realLift_apply _root_.OAI.VelocityDetection.PeriodicSpace.realLift_neg _root_.OAI.VelocityDetection.PeriodicSpace.realLift_ofPeriodic _root_.OAI.VelocityDetection.PeriodicSpace.realLift_smul _root_.OAI.VelocityDetection.PeriodicSpace.realLift_sub _root_.OAI.VelocityDetection.PeriodicSpace.realLift_zero _root_.OAI.VelocityDetection.PeriodicSpace.translate_add _root_.OAI.VelocityDetection.PeriodicSpace.translate_apply _root_.OAI.VelocityDetection.PeriodicSpace.translate_zero _root_.OAI.VelocityDetection.Periodization.lattice_add _root_.OAI.VelocityDetection.Periodization.lattice_zero _root_.OAI.VelocityDetection.RoutingArray.driftData_scalar _root_.OAI.VelocityDetection.SmoothProfiles.impulseData_scalar _root_.OAI.VelocityDetection.TailSpace.Jets.differentiateL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_average _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_heat _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_translate _root_.OAI.VelocityDetection.TailSpace.Jets.heatExtension_of_nonneg _root_.OAI.VelocityDetection.TailSpace.Jets.laplaceL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.laplace_heat _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_restrict
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection.TailSpace.Jets
open scoped BigOperators Topology ContDiff
open Set Function Filter
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ContDiff
open scoped Topology ContDiff BigOperators
open scoped Topology ContDiff ZeroAtInfty
open scoped Topology ContDiff ZeroAtInfty BigOperators
open scoped Topology
open SpatialCalculus HeatKernels

theorem norm_value_le {n a : ℕ} (J : compatibleJets n a) (X : Coord n) :
    ‖value J X‖ ≤ ‖J‖ :=
  (norm_compatible_apply_le (entry J 0 (by omega) Fin.elim0) X).trans
    (norm_entry_le J 0 (by omega) Fin.elim0)

theorem partialD_scaled_value {a : ℕ} (J : compatibleJets 2 (a + 1))
    (X : Coord 2) (s : ℝ) (i : Fin 2) (Y : Coord 2) :
    partialD i (fun Z => value J (X + s • Z)) Y =
      s * value (differentiate i J) (X + s • Y) := by
  have hh (Z : Coord 2) := (hasFDerivAt_value J (X + s • Z)).comp Z
    (((hasFDerivAt_id Z).const_smul s).const_add X)
  simp only [Pi.smul_apply, comp_def, id_eq] at hh
  rw [partialD_eq_fderiv i (fun Z => (hh Z).differentiableAt), (hh Y).fderiv]
  simp only [ContinuousLinearMap.comp_apply, smul_apply,
    ContinuousLinearMap.id_apply, map_smul, firstGradient, sum_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul]
  simp [Pi.single_apply]

end VelocityDetection.TailSpace.Jets
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_TailSpaceIntegrableKernelValue
attribute [-instance] _root_.OAI.VelocityDetection.PeriodicSpace.Jets.instNormedAddCommGroupSubtypeDataMemSubmoduleRealCompatibleJets
attribute [-simp] _root_.OAI.VelocityDetection.JointCalculus.horizontalLinear_apply _root_.OAI.VelocityDetection.JointCalculus.projection_apply _root_.OAI.VelocityDetection.MildScalar.SupportedData.curve_apply _root_.OAI.VelocityDetection.MildScalar.SupportedData.jets_value _root_.OAI.VelocityDetection.MildScalar.SupportedData.restrict_jets _root_.OAI.VelocityDetection.MildScalar.driftKernel_apply _root_.OAI.VelocityDetection.MildScalar.extend_lowerCurve _root_.OAI.VelocityDetection.MildScalar.lowerCurve_apply _root_.OAI.VelocityDetection.MildScalar.restrict_driftKernel _root_.OAI.VelocityDetection.MildScalar.restrict_globalJets _root_.OAI.VelocityDetection.MildScalar.restrict_sourceCurve _root_.OAI.VelocityDetection.MildScalar.shortCurve_apply _root_.OAI.VelocityDetection.MildScalar.valueTailL_apply _root_.OAI.VelocityDetection.Observation.horizontal_join _root_.OAI.VelocityDetection.Observation.planeMass_lift _root_.OAI.VelocityDetection.PeriodicMild.PeriodicData.jets_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.averageL_apply _root_.OAI.VelocityDetection.PeriodicSpace.Jets.average_zero_scale _root_.OAI.VelocityDetection.PeriodicSpace.Jets.differentiate_average _root_.OAI.VelocityDetection.PeriodicSpace.Jets.differentiate_translate _root_.OAI.VelocityDetection.PeriodicSpace.Jets.evaluate_apply _root_.OAI.VelocityDetection.PeriodicSpace.Jets.glue_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_smul _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_zero _root_.OAI.VelocityDetection.PeriodicSpace.Jets.norm_translate _root_.OAI.VelocityDetection.PeriodicSpace.Jets.restrict_ofPeriodicCurve _root_.OAI.VelocityDetection.PeriodicSpace.Jets.restrict_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_entry _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_zero _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofPeriodicCurve _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofSmoothPeriodic _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofValue _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_product _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_smul _root_.OAI.VelocityDetection.PeriodicSpace.Jets.wordPartial_cons _root_.OAI.VelocityDetection.PeriodicSpace.Jets.wordPartial_nil _root_.OAI.VelocityDetection.PeriodicSpace.cover_add _root_.OAI.VelocityDetection.PeriodicSpace.cover_sub _root_.OAI.VelocityDetection.PeriodicSpace.cover_zero _root_.OAI.VelocityDetection.PeriodicSpace.mul_apply _root_.OAI.VelocityDetection.PeriodicSpace.norm_realLift _root_.OAI.VelocityDetection.PeriodicSpace.norm_translate _root_.OAI.VelocityDetection.PeriodicSpace.realLift_add _root_.OAI.VelocityDetection.PeriodicSpace.realLift_apply _root_.OAI.VelocityDetection.PeriodicSpace.realLift_neg _root_.OAI.VelocityDetection.PeriodicSpace.realLift_ofPeriodic _root_.OAI.VelocityDetection.PeriodicSpace.realLift_smul _root_.OAI.VelocityDetection.PeriodicSpace.realLift_sub _root_.OAI.VelocityDetection.PeriodicSpace.realLift_zero _root_.OAI.VelocityDetection.PeriodicSpace.translate_add _root_.OAI.VelocityDetection.PeriodicSpace.translate_apply _root_.OAI.VelocityDetection.PeriodicSpace.translate_zero _root_.OAI.VelocityDetection.Periodization.lattice_add _root_.OAI.VelocityDetection.Periodization.lattice_zero _root_.OAI.VelocityDetection.RoutingArray.driftData_scalar _root_.OAI.VelocityDetection.SmoothProfiles.impulseData_scalar _root_.OAI.VelocityDetection.TailSpace.Jets.differentiateL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_average _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_heat _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_translate _root_.OAI.VelocityDetection.TailSpace.Jets.heatExtension_of_nonneg _root_.OAI.VelocityDetection.TailSpace.Jets.laplaceL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.laplace_heat _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_restrict
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection.TailSpace.Jets
open scoped BigOperators Topology ContDiff
open Set Function Filter
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ContDiff
open scoped Topology ContDiff BigOperators
open scoped Topology ContDiff ZeroAtInfty
open scoped Topology ContDiff ZeroAtInfty BigOperators
open scoped Topology
open SpatialCalculus HeatKernels

theorem integrable_kernel_value {n a : ℕ} {k : Coord n → ℝ} (hk : Integrable k)
    (J : compatibleJets n a) (X : Coord n) (s : ℝ) :
    Integrable (fun Y => k Y * value J (X + s • Y)) := by
  have hs : Continuous (fun Y : Coord n => s • Y) := continuous_id.const_smul s
  have hc : Continuous (fun Y : Coord n => value J (X + s • Y)) :=
    (contDiff_value J).continuous.comp (continuous_const.add hs)
  exact hk.mul_bdd hc.aestronglyMeasurable (Eventually.of_forall (fun Y => norm_value_le J _))

theorem moment_average_eq {a : ℕ} (J : compatibleJets 2 (a + 1)) (s : ℝ) (i : Fin 2) :
    average (momentKernel i) s (restrict (Nat.le_succ a) J) =
      s • average (normal 2) s (differentiate i J) := by
  apply value_injective
  ext X
  simp only [value_average (integrable_momentKernel i), restrict_value, value_smul,
    Pi.smul_apply, smul_eq_mul, value_average (integrable_normal 2)]
  have hu : Differentiable ℝ (fun Y => value J (X + s • Y)) := by
    apply ((contDiff_value J).differentiable (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)).comp
    exact (differentiable_const X).add (differentiable_id.const_smul s)
  have hn : Differentiable ℝ (normal 2) := contDiff_normal.differentiable (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)
  have hd (Y : Coord 2) : fderiv ℝ (normal 2) Y (Pi.single i 1) = -momentKernel i Y := by
    rw [← partialD_eq_fderiv i hn, partialD_normal]
  have hdu (Y : Coord 2) : fderiv ℝ (fun Z => value J (X + s • Z)) Y (Pi.single i 1) =
      s * value (differentiate i J) (X + s • Y) := by
    rw [← partialD_eq_fderiv i hu, partialD_scaled_value]
  have hh := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (f := normal 2) (g := fun Y => value J (X + s • Y)) (v := Pi.single i 1)
    (by simp only [hd, neg_mul]; exact (integrable_kernel_value (integrable_momentKernel i) J X s).neg)
    (by
      simp only [hdu]
      simpa only [mul_left_comm] using
        (integrable_kernel_value (integrable_normal 2) (differentiate i J) X s).const_mul s)
    (integrable_kernel_value (integrable_normal 2) J X s)
    (fun Y _ => hn Y) (fun Y _ => hu Y)
  simp only [hd, hdu, neg_mul, integral_neg, neg_neg] at hh
  rw [show (fun Y => normal 2 Y * (s * value (differentiate i J) (X + s • Y))) =
    (fun Y => s * (normal 2 Y * value (differentiate i J) (X + s • Y))) by
      ext Y; ring, integral_const_mul] at hh
  exact hh.symm

end VelocityDetection.TailSpace.Jets
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_TailSpaceRestrictRestrict
attribute [-instance] _root_.OAI.VelocityDetection.PeriodicSpace.Jets.instNormedAddCommGroupSubtypeDataMemSubmoduleRealCompatibleJets
attribute [-simp] _root_.OAI.VelocityDetection.JointCalculus.horizontalLinear_apply _root_.OAI.VelocityDetection.JointCalculus.projection_apply _root_.OAI.VelocityDetection.MildScalar.SupportedData.curve_apply _root_.OAI.VelocityDetection.MildScalar.SupportedData.jets_value _root_.OAI.VelocityDetection.MildScalar.SupportedData.restrict_jets _root_.OAI.VelocityDetection.MildScalar.driftKernel_apply _root_.OAI.VelocityDetection.MildScalar.extend_lowerCurve _root_.OAI.VelocityDetection.MildScalar.lowerCurve_apply _root_.OAI.VelocityDetection.MildScalar.restrict_driftKernel _root_.OAI.VelocityDetection.MildScalar.restrict_globalJets _root_.OAI.VelocityDetection.MildScalar.restrict_sourceCurve _root_.OAI.VelocityDetection.MildScalar.shortCurve_apply _root_.OAI.VelocityDetection.MildScalar.valueTailL_apply _root_.OAI.VelocityDetection.Observation.horizontal_join _root_.OAI.VelocityDetection.Observation.planeMass_lift _root_.OAI.VelocityDetection.PeriodicMild.PeriodicData.jets_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.averageL_apply _root_.OAI.VelocityDetection.PeriodicSpace.Jets.average_zero_scale _root_.OAI.VelocityDetection.PeriodicSpace.Jets.differentiate_average _root_.OAI.VelocityDetection.PeriodicSpace.Jets.differentiate_translate _root_.OAI.VelocityDetection.PeriodicSpace.Jets.evaluate_apply _root_.OAI.VelocityDetection.PeriodicSpace.Jets.glue_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_smul _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_zero _root_.OAI.VelocityDetection.PeriodicSpace.Jets.norm_translate _root_.OAI.VelocityDetection.PeriodicSpace.Jets.restrict_ofPeriodicCurve _root_.OAI.VelocityDetection.PeriodicSpace.Jets.restrict_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_entry _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_zero _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofPeriodicCurve _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofSmoothPeriodic _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofValue _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_product _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_smul _root_.OAI.VelocityDetection.PeriodicSpace.Jets.wordPartial_cons _root_.OAI.VelocityDetection.PeriodicSpace.Jets.wordPartial_nil _root_.OAI.VelocityDetection.PeriodicSpace.cover_add _root_.OAI.VelocityDetection.PeriodicSpace.cover_sub _root_.OAI.VelocityDetection.PeriodicSpace.cover_zero _root_.OAI.VelocityDetection.PeriodicSpace.mul_apply _root_.OAI.VelocityDetection.PeriodicSpace.norm_realLift _root_.OAI.VelocityDetection.PeriodicSpace.norm_translate _root_.OAI.VelocityDetection.PeriodicSpace.realLift_add _root_.OAI.VelocityDetection.PeriodicSpace.realLift_apply _root_.OAI.VelocityDetection.PeriodicSpace.realLift_neg _root_.OAI.VelocityDetection.PeriodicSpace.realLift_ofPeriodic _root_.OAI.VelocityDetection.PeriodicSpace.realLift_smul _root_.OAI.VelocityDetection.PeriodicSpace.realLift_sub _root_.OAI.VelocityDetection.PeriodicSpace.realLift_zero _root_.OAI.VelocityDetection.PeriodicSpace.translate_add _root_.OAI.VelocityDetection.PeriodicSpace.translate_apply _root_.OAI.VelocityDetection.PeriodicSpace.translate_zero _root_.OAI.VelocityDetection.Periodization.lattice_add _root_.OAI.VelocityDetection.Periodization.lattice_zero _root_.OAI.VelocityDetection.RoutingArray.driftData_scalar _root_.OAI.VelocityDetection.SmoothProfiles.impulseData_scalar _root_.OAI.VelocityDetection.TailSpace.Jets.differentiateL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_average _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_heat _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_translate _root_.OAI.VelocityDetection.TailSpace.Jets.heatExtension_of_nonneg _root_.OAI.VelocityDetection.TailSpace.Jets.laplace_heat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection.TailSpace.Jets
open scoped BigOperators Topology ContDiff
open Set Function Filter
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ContDiff
open scoped Topology ContDiff BigOperators
open scoped Topology ContDiff ZeroAtInfty
open scoped Topology ContDiff ZeroAtInfty BigOperators
open scoped Topology
open HeatKernels SpatialCalculus

@[simp] theorem restrict_differentiate {n a b : ℕ} (hab : a ≤ b) (i : Fin n)
    (J : compatibleJets n (b + 1)) :
    restrict hab (differentiate i J) =
      differentiate i (restrict (Nat.add_le_add_right hab 1) J) := by
  apply value_injective
  simp only [restrict_value, value_differentiate]

theorem heatGradient_restrict {a : ℕ} {ν t : ℝ} (hν : 0 < ν) (ht : 0 < t)
    (i : Fin 2) (J : compatibleJets 2 (a + 1)) :
    heatGradient ν t i (restrict (Nat.le_succ a) J) = heat ν t (differentiate i J) := by
  have hr : Real.sqrt (2 * ν * t) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  change -(Real.sqrt (2 * ν * t))⁻¹ • average (momentKernel i)
    (-Real.sqrt (2 * ν * t)) (restrict (Nat.le_succ a) J) = _
  rw [moment_average_eq, smul_smul]
  simp only [neg_mul_neg, inv_mul_cancel₀ hr, one_smul]
  rfl

theorem value_laplaceJet {n a : ℕ} (J : compatibleJets n (a + 2)) (X : Coord n) :
    value (laplaceJet J) X = ∑ i : Fin n, partialD i (partialD i (value J)) X := by
  change evaluate X (∑ i : Fin n, differentiate i (differentiate i J)) = _
  rw [map_sum]
  simp only [evaluate_apply, value_differentiate]

end VelocityDetection.TailSpace.Jets
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_TailSpaceHeatExtension
attribute [-instance] _root_.OAI.VelocityDetection.PeriodicSpace.Jets.instCompleteSpaceSubtypeDataMemSubmoduleRealCompatibleJets _root_.OAI.VelocityDetection.PeriodicSpace.Jets.instNormedAddCommGroupSubtypeDataMemSubmoduleRealCompatibleJets
attribute [-simp] _root_.OAI.VelocityDetection.JointCalculus.horizontalLinear_apply _root_.OAI.VelocityDetection.JointCalculus.projection_apply _root_.OAI.VelocityDetection.MildScalar.SupportedData.curve_apply _root_.OAI.VelocityDetection.MildScalar.SupportedData.jets_value _root_.OAI.VelocityDetection.MildScalar.SupportedData.restrict_jets _root_.OAI.VelocityDetection.MildScalar.driftKernel_apply _root_.OAI.VelocityDetection.MildScalar.extend_lowerCurve _root_.OAI.VelocityDetection.MildScalar.lowerCurve_apply _root_.OAI.VelocityDetection.MildScalar.restrict_driftKernel _root_.OAI.VelocityDetection.MildScalar.restrict_globalJets _root_.OAI.VelocityDetection.MildScalar.restrict_sourceCurve _root_.OAI.VelocityDetection.MildScalar.shortCurve_apply _root_.OAI.VelocityDetection.MildScalar.valueTailL_apply _root_.OAI.VelocityDetection.Observation.horizontal_join _root_.OAI.VelocityDetection.Observation.planeMass_lift _root_.OAI.VelocityDetection.PeriodicMild.PeriodicData.jets_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.averageL_apply _root_.OAI.VelocityDetection.PeriodicSpace.Jets.average_zero_scale _root_.OAI.VelocityDetection.PeriodicSpace.Jets.differentiate_average _root_.OAI.VelocityDetection.PeriodicSpace.Jets.differentiate_translate _root_.OAI.VelocityDetection.PeriodicSpace.Jets.evaluate_apply _root_.OAI.VelocityDetection.PeriodicSpace.Jets.glue_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_smul _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_zero _root_.OAI.VelocityDetection.PeriodicSpace.Jets.norm_translate _root_.OAI.VelocityDetection.PeriodicSpace.Jets.restrict_ofPeriodicCurve _root_.OAI.VelocityDetection.PeriodicSpace.Jets.restrict_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_entry _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_zero _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofPeriodicCurve _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofSmoothPeriodic _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofValue _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_product _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_smul _root_.OAI.VelocityDetection.PeriodicSpace.Jets.wordPartial_cons _root_.OAI.VelocityDetection.PeriodicSpace.Jets.wordPartial_nil _root_.OAI.VelocityDetection.PeriodicSpace.cover_add _root_.OAI.VelocityDetection.PeriodicSpace.cover_sub _root_.OAI.VelocityDetection.PeriodicSpace.cover_zero _root_.OAI.VelocityDetection.PeriodicSpace.mul_apply _root_.OAI.VelocityDetection.PeriodicSpace.norm_realLift _root_.OAI.VelocityDetection.PeriodicSpace.norm_translate _root_.OAI.VelocityDetection.PeriodicSpace.realLift_add _root_.OAI.VelocityDetection.PeriodicSpace.realLift_apply _root_.OAI.VelocityDetection.PeriodicSpace.realLift_neg _root_.OAI.VelocityDetection.PeriodicSpace.realLift_ofPeriodic _root_.OAI.VelocityDetection.PeriodicSpace.realLift_smul _root_.OAI.VelocityDetection.PeriodicSpace.realLift_sub _root_.OAI.VelocityDetection.PeriodicSpace.realLift_zero _root_.OAI.VelocityDetection.PeriodicSpace.translate_add _root_.OAI.VelocityDetection.PeriodicSpace.translate_apply _root_.OAI.VelocityDetection.PeriodicSpace.translate_zero _root_.OAI.VelocityDetection.Periodization.lattice_add _root_.OAI.VelocityDetection.Periodization.lattice_zero _root_.OAI.VelocityDetection.RoutingArray.driftData_scalar _root_.OAI.VelocityDetection.SmoothProfiles.impulseData_scalar
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection.TailSpace.Jets
open scoped BigOperators Topology ContDiff
open Set Function Filter
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ContDiff
open scoped Topology ContDiff BigOperators
open scoped Topology ContDiff ZeroAtInfty
open scoped Topology ContDiff ZeroAtInfty BigOperators
open scoped Topology

@[simp] theorem restrict_laplace {n a b : ℕ} (hab : a ≤ b)
    (J : compatibleJets n (b+2)) :
    restrict hab (laplaceJet J) = laplaceJet (restrict (Nat.add_le_add_right hab 2) J) := by
  change restrictL hab (∑ i : Fin n, differentiate i (differentiate i J)) = _
  rw [map_sum]
  simp only [restrictL_apply, restrict_differentiate, laplaceJet]

end VelocityDetection.TailSpace.Jets
end

noncomputable section
namespace VelocityDetection.TailSpace.Jets
open scoped BigOperators Topology ContDiff
open Set Function Filter
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ContDiff
open scoped Topology ContDiff BigOperators
open scoped Topology ContDiff ZeroAtInfty
open scoped Topology ContDiff ZeroAtInfty BigOperators
open scoped Topology

theorem hasDerivAt_of_evaluations {a : ℕ} {F G : ℝ → compatibleJets 2 a}
    (hG : Continuous G)
    (hd : ∀ t X, HasDerivAt (fun s => value (F s) X) (value (G t) X) t) (t : ℝ) :
    HasDerivAt F (G t) t := by
  have he (s : ℝ) : F s = F 0 + ∫ r in (0:ℝ)..s, G r := by
    apply value_injective
    funext X
    change value (F s) X = evaluate X (F 0 + ∫ r in (0:ℝ)..s, G r)
    rw [map_add]
    have hh := (evaluate (a := a) X).intervalIntegral_comp_comm (μ := volume)
      (hG.intervalIntegrable 0 s)
    rw [← hh]
    simp only [evaluate_apply]
    have hc : Continuous (fun r : ℝ => value (G r) X) := (evaluate X).continuous.comp hG
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hd r X)
      (hc.intervalIntegrable 0 s)]
    ring
  let : SecondCountableTopologyEither ℝ (compatibleJets 2 a) :=
    secondCountableTopologyEither_of_left _ _
  have hh := (intervalIntegral.integral_hasDerivAt_right (E := compatibleJets 2 a)
    (hG.intervalIntegrable 0 t) hG.stronglyMeasurable.stronglyMeasurableAtFilter
    hG.continuousAt).const_add (F 0)
  exact hh.congr_of_eventuallyEq (Eventually.of_forall he)

end VelocityDetection.TailSpace.Jets
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_MildScalarTimeDerivative
attribute [-instance] _root_.OAI.VelocityDetection.PeriodicSpace.Jets.instNormedAddCommGroupSubtypeDataMemSubmoduleRealCompatibleJets _root_.OAI.VelocityDetection.PeriodicSpace.Jets.instNormedSpaceRealSubtypeDataMemSubmoduleCompatibleJets
attribute [-simp] _root_.OAI.VelocityDetection.JointCalculus.horizontalLinear_apply _root_.OAI.VelocityDetection.JointCalculus.projection_apply _root_.OAI.VelocityDetection.MildScalar.valueTailL_apply _root_.OAI.VelocityDetection.Observation.horizontal_join _root_.OAI.VelocityDetection.Observation.planeMass_lift _root_.OAI.VelocityDetection.PeriodicMild.PeriodicData.jets_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.averageL_apply _root_.OAI.VelocityDetection.PeriodicSpace.Jets.average_zero_scale _root_.OAI.VelocityDetection.PeriodicSpace.Jets.differentiate_average _root_.OAI.VelocityDetection.PeriodicSpace.Jets.differentiate_translate _root_.OAI.VelocityDetection.PeriodicSpace.Jets.evaluate_apply _root_.OAI.VelocityDetection.PeriodicSpace.Jets.glue_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_smul _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_zero _root_.OAI.VelocityDetection.PeriodicSpace.Jets.norm_translate _root_.OAI.VelocityDetection.PeriodicSpace.Jets.restrict_ofPeriodicCurve _root_.OAI.VelocityDetection.PeriodicSpace.Jets.restrict_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_entry _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_zero _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofPeriodicCurve _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofSmoothPeriodic _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofValue _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_product _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_smul _root_.OAI.VelocityDetection.PeriodicSpace.Jets.wordPartial_cons _root_.OAI.VelocityDetection.PeriodicSpace.Jets.wordPartial_nil _root_.OAI.VelocityDetection.PeriodicSpace.cover_add _root_.OAI.VelocityDetection.PeriodicSpace.cover_sub _root_.OAI.VelocityDetection.PeriodicSpace.cover_zero _root_.OAI.VelocityDetection.PeriodicSpace.mul_apply _root_.OAI.VelocityDetection.PeriodicSpace.norm_realLift _root_.OAI.VelocityDetection.PeriodicSpace.norm_translate _root_.OAI.VelocityDetection.PeriodicSpace.realLift_add _root_.OAI.VelocityDetection.PeriodicSpace.realLift_apply _root_.OAI.VelocityDetection.PeriodicSpace.realLift_neg _root_.OAI.VelocityDetection.PeriodicSpace.realLift_ofPeriodic _root_.OAI.VelocityDetection.PeriodicSpace.realLift_smul _root_.OAI.VelocityDetection.PeriodicSpace.realLift_sub _root_.OAI.VelocityDetection.PeriodicSpace.realLift_zero _root_.OAI.VelocityDetection.PeriodicSpace.translate_add _root_.OAI.VelocityDetection.PeriodicSpace.translate_apply _root_.OAI.VelocityDetection.PeriodicSpace.translate_zero _root_.OAI.VelocityDetection.Periodization.lattice_add _root_.OAI.VelocityDetection.Periodization.lattice_zero _root_.OAI.VelocityDetection.RoutingArray.driftData_scalar _root_.OAI.VelocityDetection.SmoothProfiles.impulseData_scalar
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection.MildScalar.SupportedData
open scoped BigOperators Topology ContDiff
open Set Function Filter
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ContDiff
open scoped Topology ContDiff BigOperators
open scoped Topology ContDiff ZeroAtInfty
open scoped Topology ContDiff ZeroAtInfty BigOperators
open scoped Topology
open TailSpace.Jets

theorem hasDerivAt_scalar (d : SupportedData) (t : ℝ) (X : Coord 2) :
    HasDerivAt (fun s => d.scalar s X) (d.timeDerivative.scalar t X) t := by
  have hh := (d.smooth.differentiable (by simp) (t,X)).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_id t).prodMk (hasDerivAt_const t X))
  simpa only [comp_def, id_eq, uncurry_apply_pair, timeDerivative, JointCalculus.dAlong] using hh

theorem hasDerivAt_jets (d : SupportedData) (a : ℕ) (t : ℝ) :
    HasDerivAt (d.jets a) (d.timeDerivative.jets a t) t := by
  apply hasDerivAt_of_evaluations (d.timeDerivative.continuous_jets a)
  intro r X
  exact d.hasDerivAt_scalar r X

theorem contDiff_jets_nat (k : ℕ) (d : SupportedData) (a : ℕ) :
    ContDiff ℝ k (d.jets a) := by
  induction k generalizing d with
  | zero => exact contDiff_zero.mpr (d.continuous_jets a)
  | succ k ih =>
    apply contDiff_succ_iff_hasFDerivAt.mpr
    refine ⟨fun t => (1 : ℝ →L[ℝ] ℝ).smulRight (d.timeDerivative.jets a t), ?_, ?_⟩
    · exact (ContinuousLinearMap.smulRightL ℝ ℝ (E a) 1).contDiff.comp (ih d.timeDerivative)
    · intro t
      exact (d.hasDerivAt_jets a t).hasFDerivAt

end VelocityDetection.MildScalar.SupportedData
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_TailSpaceContinuousProduct
attribute [-instance] _root_.OAI.VelocityDetection.PeriodicSpace.Jets.instNormedAddCommGroupSubtypeDataMemSubmoduleRealCompatibleJets
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection.TailSpace.Jets
open scoped BigOperators Topology ContDiff
open Set Function Filter
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ContDiff
open scoped Topology ContDiff BigOperators
open scoped Topology ContDiff ZeroAtInfty
open scoped Topology ContDiff ZeroAtInfty BigOperators
open scoped Topology

theorem continuous_product {n a : ℕ} :
    Continuous (fun p : compatibleJets n a × compatibleJets n a => product p.1 p.2) := by
  have hc : Continuous (fun p : compatibleJets n a × compatibleJets n a => productL n a p.1) :=
    (productL n a).continuous.comp continuous_fst
  exact hc.clm_apply continuous_snd

end VelocityDetection.TailSpace.Jets
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_MildScalarGlobalJetsClamp
attribute [-instance] _root_.OAI.VelocityDetection.PeriodicSpace.Jets.instCompleteSpaceSubtypeDataMemSubmoduleRealCompatibleJets _root_.OAI.VelocityDetection.PeriodicSpace.Jets.instNormedAddCommGroupSubtypeDataMemSubmoduleRealCompatibleJets _root_.OAI.VelocityDetection.PeriodicSpace.Jets.instNormedSpaceRealSubtypeDataMemSubmoduleCompatibleJets
attribute [-simp] _root_.OAI.VelocityDetection.JointCalculus.horizontalLinear_apply _root_.OAI.VelocityDetection.JointCalculus.projection_apply _root_.OAI.VelocityDetection.Observation.horizontal_join _root_.OAI.VelocityDetection.Observation.planeMass_lift _root_.OAI.VelocityDetection.PeriodicMild.PeriodicData.jets_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.averageL_apply _root_.OAI.VelocityDetection.PeriodicSpace.Jets.average_zero_scale _root_.OAI.VelocityDetection.PeriodicSpace.Jets.differentiate_average _root_.OAI.VelocityDetection.PeriodicSpace.Jets.differentiate_translate _root_.OAI.VelocityDetection.PeriodicSpace.Jets.evaluate_apply _root_.OAI.VelocityDetection.PeriodicSpace.Jets.glue_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_smul _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_zero _root_.OAI.VelocityDetection.PeriodicSpace.Jets.norm_translate _root_.OAI.VelocityDetection.PeriodicSpace.Jets.restrict_ofPeriodicCurve _root_.OAI.VelocityDetection.PeriodicSpace.Jets.restrict_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_entry _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_zero _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofPeriodicCurve _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofSmoothPeriodic _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofValue _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_product _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_smul _root_.OAI.VelocityDetection.PeriodicSpace.Jets.wordPartial_cons _root_.OAI.VelocityDetection.PeriodicSpace.Jets.wordPartial_nil _root_.OAI.VelocityDetection.PeriodicSpace.cover_add _root_.OAI.VelocityDetection.PeriodicSpace.cover_sub _root_.OAI.VelocityDetection.PeriodicSpace.cover_zero _root_.OAI.VelocityDetection.PeriodicSpace.mul_apply _root_.OAI.VelocityDetection.PeriodicSpace.norm_realLift _root_.OAI.VelocityDetection.PeriodicSpace.norm_translate _root_.OAI.VelocityDetection.PeriodicSpace.realLift_add _root_.OAI.VelocityDetection.PeriodicSpace.realLift_apply _root_.OAI.VelocityDetection.PeriodicSpace.realLift_neg _root_.OAI.VelocityDetection.PeriodicSpace.realLift_ofPeriodic _root_.OAI.VelocityDetection.PeriodicSpace.realLift_smul _root_.OAI.VelocityDetection.PeriodicSpace.realLift_sub _root_.OAI.VelocityDetection.PeriodicSpace.realLift_zero _root_.OAI.VelocityDetection.PeriodicSpace.translate_add _root_.OAI.VelocityDetection.PeriodicSpace.translate_apply _root_.OAI.VelocityDetection.PeriodicSpace.translate_zero _root_.OAI.VelocityDetection.Periodization.lattice_add _root_.OAI.VelocityDetection.Periodization.lattice_zero _root_.OAI.VelocityDetection.RoutingArray.driftData_scalar _root_.OAI.VelocityDetection.SmoothProfiles.impulseData_scalar
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection.MildScalar
open scoped BigOperators Topology ContDiff
open Set Function Filter
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ContDiff
open scoped Topology ContDiff BigOperators
open scoped Topology ContDiff ZeroAtInfty
open scoped Topology ContDiff ZeroAtInfty BigOperators
open scoped Topology
open TailSpace.Jets WeakVolterra
variable {ν : ℝ} (hν : 0 < ν) (W : Fin 2 → SupportedData) (g : SupportedData)

@[simp] theorem globalJets_clamp (a : ℕ) (t : ℝ) :
    globalJets hν W g a (max t 0) = globalJets hν W g a t := by
  exact globalJets_eq_finite hν W g
    (show 0 ≤ max t 0 + 1 by positivity)
    (show max t 0 ∈ Icc 0 (max t 0 + 1) from ⟨le_max_right _ _, by linarith⟩) a

theorem continuous_globalJets (a : ℕ) : Continuous (globalJets hν W g a) := by
  have hh := (continuousOn_globalJets hν W g a).comp_continuous
    (continuous_id.max continuous_const) (fun t : ℝ => le_max_right t 0)
  simp only [Function.comp_def, globalJets_clamp, id_eq] at hh
  convert hh using 1
  all_goals try with_reducible_and_instances rfl

theorem continuous_pdeSource (a : ℕ) : Continuous (pdeSource hν W g a) := by
  have hm (i : Fin 2) : Continuous (fun t : ℝ =>
      product ((W i).jets (a+1) t) (globalJets hν W g (a+1) t)) :=
    continuous_product.comp
      (((W i).continuous_jets (a+1)).prodMk (continuous_globalJets hν W g (a+1)))
  have hd (i : Fin 2) : Continuous (fun t : ℝ =>
      differentiate i (product ((W i).jets (a+1) t) (globalJets hν W g (a+1) t))) :=
    (differentiateL (n := 2) (a := a) i).continuous.comp (hm i)
  exact (g.continuous_jets a).sub (continuous_finsetSum _ (fun i _ => hd i))

@[simp] theorem restrict_pdeSource {a b : ℕ} (hab : a ≤ b) (t : ℝ) :
    restrict hab (pdeSource hν W g b t) = pdeSource hν W g a t := by
  change restrictL hab (g.jets b t - ∑ i : Fin 2,
    differentiate i (product ((W i).jets (b+1) t) (globalJets hν W g (b+1) t))) = _
  rw [map_sub, map_sum]
  simp only [restrictL_apply, SupportedData.restrict_jets, restrict_differentiate,
    restrict_product, restrict_globalJets, pdeSource]

private theorem drift_global {T : ℝ} (hT : 0 ≤ T) {r s : ℝ}
    (hr : r ∈ Icc 0 T) (hs : 0 < s) (a : ℕ) :
    driftKernel hT (ν := ν) (fun i => (W i).curve T a) s r
      (extend hT (finiteSolution hν W g hT a) r) =
      -∑ i : Fin 2, heat ν s (differentiate i
        (product ((W i).jets (a+1) r) (globalJets hν W g (a+1) r))) := by
  simp only [driftKernel_apply, extend_of_mem hT _ hr, SupportedData.curve_apply]
  rw [← globalJets_eq_finite hν W g hT hr a]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  have hh := heatGradient_restrict hν hs i
    (product ((W i).jets (a+1) r) (globalJets hν W g (a+1) r))
  simpa only [restrict_product, SupportedData.restrict_jets, restrict_globalJets] using hh

theorem globalJets_mild (a : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    globalJets hν W g a t =
      (∫ s in Ioc (0:ℝ) t, heat ν s (extend ht (g.curve t a) (t-s))) +
        ∫ s in Ioc (0:ℝ) t,
          driftKernel ht (ν := ν) (fun i => (W i).curve t a) s (t-s)
            (extend ht (finiteSolution hν W g ht a) (t-s)) := by
  have he := evolution_mild ht hν (fun i => (W i).curve t a) (g.curve t a)
    (show Icc (0:ℝ) t from ⟨t,ht,le_rfl⟩)
  change finiteSolution hν W g ht a ⟨t,ht,le_rfl⟩ = _ at he
  rw [← globalJets_eq_finite hν W g ht ⟨ht,le_rfl⟩ a] at he
  rw [sourceCurve_apply] at he
  change globalJets hν W g a t =
    (∫ s in Ioc (0:ℝ) t, heat ν s (extend ht (g.curve t a) (t-s))) +
      ∫ s in Ioc (0:ℝ) t,
        driftKernel ht (ν := ν) (fun i => (W i).curve t a) s (t-s)
          (extend ht (finiteSolution hν W g ht a) (t-s)) at he
  exact he

private theorem heat_sub_sum (a : ℕ) (ν s : ℝ) (v : E a) (z : Fin 2 → E a) :
    heat ν s (v - ∑ i, z i) = heat ν s v + -(∑ i, heat ν s (z i)) := by
  have h := (heat (a := a) ν s).map_sub v (∑ i, z i)
  have hh := map_sum (heat (a := a) ν s) z Finset.univ
  rw [hh] at h
  exact h.trans (sub_eq_add_neg _ _)

private theorem combined_integrands (a : ℕ) {t s : ℝ} (ht : 0 ≤ t)
    (hs : s ∈ Ioc (0:ℝ) t) :
    heat ν s (extend ht (g.curve t a) (t-s)) +
      driftKernel ht (ν := ν) (fun i => (W i).curve t a) s (t-s)
        (extend ht (finiteSolution hν W g ht a) (t-s)) =
      heat ν s (pdeSource hν W g a (t-s)) := by
  have hr : t-s ∈ Icc 0 t := ⟨by linarith [hs.2], by linarith [hs.1]⟩
  rw [extend_of_mem ht (g.curve t a) hr, SupportedData.curve_apply,
    drift_global hν W g ht hr hs.1 a]
  exact (heat_sub_sum a ν s (g.jets a (t-s)) (fun i =>
    differentiate i (product ((W i).jets (a+1) (t-s))
      (globalJets hν W g (a+1) (t-s))))).symm

theorem globalJets_integral (a : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    globalJets hν W g a t =
      ∫ s in Ioc (0:ℝ) t, heat ν s (pdeSource hν W g a (t-s)) := by
  have he := globalJets_mild hν W g a ht
  have hiS := integrableOn_source ht (g.curve t a) ν t
  have hiD := integrableOn_drift ht hν (fun i => (W i).curve t a)
    (finiteSolution hν W g ht a) (show t ∈ Icc 0 t from ⟨ht,le_rfl⟩)
  rw [← integral_add hiS hiD] at he
  refine he.trans ?_
  apply setIntegral_congr_fun measurableSet_Ioc
  intro s hs
  exact combined_integrands hν W g a ht hs

end VelocityDetection.MildScalar
end

noncomputable section
namespace VelocityDetection.MildScalar
open scoped BigOperators Topology ContDiff
open Set Function Filter
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ContDiff
open scoped Topology ContDiff BigOperators
open scoped Topology ContDiff ZeroAtInfty
open scoped Topology ContDiff ZeroAtInfty BigOperators
open scoped Topology
open TailSpace.Jets WeakVolterra
variable {ν : ℝ} (hν : 0 < ν) (W : Fin 2 → SupportedData) (g : SupportedData)

theorem globalJets_integral_time (a : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    globalJets hν W g a t =
      ∫ r in (0:ℝ)..t, heat ν (t-r) (pdeSource hν W g a r) := by
  rw [globalJets_integral hν W g a ht]
  rw [← intervalIntegral.integral_of_le ht]
  have hh := intervalIntegral.integral_comp_sub_left
    (f := fun r : ℝ => heat ν (t-r) (pdeSource hν W g a r)) (a := 0) (b := t) t
  simpa only [sub_sub_cancel, sub_self, sub_zero] using hh

@[simp] theorem globalJets_zero (a : ℕ) : globalJets hν W g a 0 = 0 := by
  rw [globalJets_integral_time hν W g a (le_refl 0), intervalIntegral.integral_same]

@[simp] theorem globalJets_nonpos (a : ℕ) {t : ℝ} (ht : t ≤ 0) :
    globalJets hν W g a t = 0 := by
  rw [← globalJets_clamp hν W g a t, max_eq_right ht, globalJets_zero]

theorem continuous_timeGenerator (a : ℕ) : Continuous (timeGenerator hν W g a) := by
  have hc : Continuous (fun t : ℝ => laplaceJet (globalJets hν W g (a+2) t)) :=
    (laplaceL 2 a).continuous.comp (continuous_globalJets hν W g (a+2))
  exact (hc.const_smul ν).add (continuous_pdeSource hν W g a)

theorem scalar_C1Tails : TailSpace.C1Tails (scalar hν W g) := by
  let F : ℝ → TailSpace.compatible 2 := fun t => valueTailL 0 (globalJets hν W g 0 t)
  let G : ℝ → TailSpace.compatible 2 := fun t => valueTailL 0 (timeGenerator hν W g 0 t)
  have hF : Continuous F := (valueTailL 0).continuous.comp (continuous_globalJets hν W g 0)
  have hG : Continuous G := (valueTailL 0).continuous.comp (continuous_timeGenerator hν W g 0)
  refine ⟨F, G, hF.continuousOn, hG.continuousOn, fun _ _ => rfl, ?_⟩
  intro t ht
  have hh : HasFDerivAt (valueTailL 0) (valueTailL 0) (globalJets hν W g 0 t) :=
    ContinuousLinearMap.hasFDerivAt (𝕜 := ℝ) (E := E 0)
      (F := TailSpace.compatible 2) (valueTailL 0)
  have hc := HasFDerivAt.comp_hasDerivWithinAt (𝕜 := ℝ)
    (F := E 0) (E := TailSpace.compatible 2) (l := valueTailL 0)
    (l' := valueTailL 0) t hh (hasDerivWithinAt_globalJets hν W g 0 ht)
  exact hc

end VelocityDetection.MildScalar
end

noncomputable section
namespace VelocityDetection.MildScalar
open scoped BigOperators Topology ContDiff
open Set Function Filter
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ContDiff
open scoped Topology ContDiff BigOperators
open scoped Topology ContDiff ZeroAtInfty
open scoped Topology ContDiff ZeroAtInfty BigOperators
open scoped Topology
open TailSpace.Jets WeakVolterra
variable {ν : ℝ} (hν : 0 < ν) (W : Fin 2 → SupportedData) (g : SupportedData)
variable (hg : ∀ t : ℝ, t ≤ 0 → ∀ X, g.scalar t X = 0)
include hg

theorem sourceJets_nonpos (a : ℕ) {t : ℝ} (ht : t ≤ 0) : g.jets a t = 0 := by
  apply value_injective
  funext X
  exact hg t ht X

@[simp] theorem timeGenerator_nonpos (a : ℕ) {t : ℝ} (ht : t ≤ 0) :
    timeGenerator hν W g a t = 0 := by
  have hm (i : Fin 2) :
      product ((W i).jets (a+1) t) (globalJets hν W g (a+1) t) = 0 := by
    rw [globalJets_nonpos hν W g (a+1) ht]
    exact (productL 2 (a+1) ((W i).jets (a+1) t)).map_zero
  simp only [timeGenerator, pdeSource, sourceJets_nonpos g hg a ht,
    globalJets_nonpos hν W g (a+2) ht, ← laplaceL_apply, map_zero,
    hm, ← differentiateL_apply, map_zero, smul_zero, Finset.sum_const_zero,
    sub_zero, zero_add]

theorem hasDerivAt_globalJets (a : ℕ) (t : ℝ) :
    HasDerivAt (globalJets hν W g a) (timeGenerator hν W g a t) t := by
  by_cases ht : 0 < t
  · exact (hasDerivWithinAt_globalJets hν W g a ht.le).hasDerivAt (Ici_mem_nhds ht)
  · have ht' : t ≤ 0 := le_of_not_gt ht
    rw [timeGenerator_nonpos hν W g hg a ht']
    by_cases hlt : t < 0
    · apply (hasDerivAt_const t (0 : E a)).congr_of_eventuallyEq
      filter_upwards [Iio_mem_nhds hlt] with r hr
      exact globalJets_nonpos hν W g a (le_of_lt hr)
    · have he : t = 0 := le_antisymm ht' (le_of_not_gt hlt)
      subst t
      have hl : HasDerivWithinAt (globalJets hν W g a) 0 (Iic (0:ℝ)) 0 := by
        apply (hasDerivWithinAt_const (0:ℝ) (Iic 0) (0 : E a)).congr_of_mem
        · intro r hr
          exact globalJets_nonpos hν W g a hr
        · exact (show (0:ℝ) ∈ Iic (0:ℝ) from le_refl (0:ℝ))
      have hr := hasDerivWithinAt_globalJets hν W g a (le_refl 0)
      rw [timeGenerator_nonpos hν W g hg a (le_refl 0)] at hr
      simpa only [Iic_union_Ici, hasDerivWithinAt_univ] using hl.union hr

theorem contDiff_globalJets_nat (k : ℕ) (a : ℕ) :
    ContDiff ℝ k (globalJets hν W g a) := by
  induction k generalizing a with
  | zero => exact contDiff_zero.mpr (continuous_globalJets hν W g a)
  | succ k ih =>
    have hp : ContDiff ℝ k (pdeSource hν W g a) := by
      have hm (i : Fin 2) : ContDiff ℝ k (fun t : ℝ =>
          product ((W i).jets (a+1) t) (globalJets hν W g (a+1) t)) :=
        ((productL 2 (a+1)).contDiff.comp
          ((W i).contDiff_jets_nat k (a+1))).clm_apply (ih (a+1))
      have hd (i : Fin 2) : ContDiff ℝ k (fun t : ℝ =>
          differentiate i (product ((W i).jets (a+1) t) (globalJets hν W g (a+1) t))) :=
        (differentiateL (n := 2) (a := a) i).contDiff.comp (hm i)
      exact (g.contDiff_jets_nat k a).sub (ContDiff.sum (fun i _ => hd i))
    have hg' : ContDiff ℝ k (timeGenerator hν W g a) :=
      (((laplaceL 2 a).contDiff.comp (ih (a+2))).const_smul ν).add hp
    apply contDiff_succ_iff_hasFDerivAt.mpr
    refine ⟨fun t => (1 : ℝ →L[ℝ] ℝ).smulRight (timeGenerator hν W g a t), ?_, ?_⟩
    · exact (ContinuousLinearMap.smulRightL ℝ ℝ (E a) 1).contDiff.comp hg'
    · intro t
      exact (hasDerivAt_globalJets hν W g hg a t).hasFDerivAt

end VelocityDetection.MildScalar
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_TailEvaluation
attribute [-instance] _root_.OAI.VelocityDetection.PeriodicSpace.Jets.instNormedAddCommGroupSubtypeDataMemSubmoduleRealCompatibleJets
attribute [-simp] _root_.OAI.VelocityDetection.JointCalculus.horizontalLinear_apply _root_.OAI.VelocityDetection.JointCalculus.projection_apply _root_.OAI.VelocityDetection.Observation.horizontal_join _root_.OAI.VelocityDetection.Observation.planeMass_lift _root_.OAI.VelocityDetection.PeriodicMild.PeriodicData.jets_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.averageL_apply _root_.OAI.VelocityDetection.PeriodicSpace.Jets.average_zero_scale _root_.OAI.VelocityDetection.PeriodicSpace.Jets.differentiate_average _root_.OAI.VelocityDetection.PeriodicSpace.Jets.differentiate_translate _root_.OAI.VelocityDetection.PeriodicSpace.Jets.evaluate_apply _root_.OAI.VelocityDetection.PeriodicSpace.Jets.glue_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_smul _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_zero _root_.OAI.VelocityDetection.PeriodicSpace.Jets.norm_translate _root_.OAI.VelocityDetection.PeriodicSpace.Jets.restrict_ofPeriodicCurve _root_.OAI.VelocityDetection.PeriodicSpace.Jets.restrict_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_entry _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_zero _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofPeriodicCurve _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofSmoothPeriodic _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofValue _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_product _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_smul _root_.OAI.VelocityDetection.PeriodicSpace.Jets.wordPartial_cons _root_.OAI.VelocityDetection.PeriodicSpace.Jets.wordPartial_nil _root_.OAI.VelocityDetection.PeriodicSpace.cover_add _root_.OAI.VelocityDetection.PeriodicSpace.cover_sub _root_.OAI.VelocityDetection.PeriodicSpace.cover_zero _root_.OAI.VelocityDetection.PeriodicSpace.mul_apply _root_.OAI.VelocityDetection.PeriodicSpace.norm_realLift _root_.OAI.VelocityDetection.PeriodicSpace.norm_translate _root_.OAI.VelocityDetection.PeriodicSpace.realLift_add _root_.OAI.VelocityDetection.PeriodicSpace.realLift_apply _root_.OAI.VelocityDetection.PeriodicSpace.realLift_neg _root_.OAI.VelocityDetection.PeriodicSpace.realLift_ofPeriodic _root_.OAI.VelocityDetection.PeriodicSpace.realLift_smul _root_.OAI.VelocityDetection.PeriodicSpace.realLift_sub _root_.OAI.VelocityDetection.PeriodicSpace.realLift_zero _root_.OAI.VelocityDetection.PeriodicSpace.translate_add _root_.OAI.VelocityDetection.PeriodicSpace.translate_apply _root_.OAI.VelocityDetection.PeriodicSpace.translate_zero _root_.OAI.VelocityDetection.Periodization.lattice_add _root_.OAI.VelocityDetection.Periodization.lattice_zero _root_.OAI.VelocityDetection.RoutingArray.driftData_scalar _root_.OAI.VelocityDetection.SmoothProfiles.impulseData_scalar
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection.TailSpace.Jets
open scoped BigOperators Topology ContDiff
open Set Function Filter
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ContDiff
open scoped Topology ContDiff BigOperators
open scoped Topology ContDiff ZeroAtInfty
open scoped Topology ContDiff ZeroAtInfty BigOperators
open scoped Topology
open MildScalar

theorem continuous_uncurry_value {a : ℕ} {J : ℝ → compatibleJets 2 a}
    (hJ : Continuous J) : Continuous (fun p : ℝ × Coord 2 => value (J p.1) p.2) := by
  have hc : Continuous (fun t : ℝ => (valueTailL a (J t)).val.1) :=
    (TailSpace.toC0 2).continuous.comp ((valueTailL a).continuous.comp hJ)
  have hb : Continuous (fun t : ℝ => (valueTailL a (J t)).val.1.toBCF) :=
    ZeroAtInftyContinuousMap.isometry_toBCF.continuous.comp hc
  exact (hb.comp continuous_fst).eval continuous_snd

theorem hasDerivAt_value_curve {a : ℕ} {J : ℝ → compatibleJets 2 a}
    {J' : compatibleJets 2 a} {t : ℝ} (hJ : HasDerivAt J J' t) (X : Coord 2) :
    HasDerivAt (fun r => value (J r) X) (value J' X) t := by
  have he : HasFDerivAt (evaluate X : compatibleJets 2 a →L[ℝ] ℝ)
      (evaluate X) (J t) :=
    ContinuousLinearMap.hasFDerivAt (𝕜 := ℝ) (E := compatibleJets 2 a) (F := ℝ) (evaluate X)
  exact HasFDerivAt.comp_hasDerivAt (𝕜 := ℝ) (F := compatibleJets 2 a) (E := ℝ)
    (l := evaluate X) (l' := evaluate X) t he hJ

theorem contDiff_uncurry_value (a : ℕ) {J : ℝ → compatibleJets 2 a}
    (hJ : ContDiff ℝ a J) : ContDiff ℝ a (fun p : ℝ × Coord 2 => value (J p.1) p.2) := by
  induction a with
  | zero => exact contDiff_zero.mpr (continuous_uncurry_value hJ.continuous)
  | succ a ih =>
    have hdc : ContDiff ℝ a (deriv J) := hJ.deriv'
    have hvT : ContDiff ℝ a (fun p : ℝ × Coord 2 => value (deriv J p.1) p.2) := by
      have hl : ContDiff ℝ a (fun t : ℝ => restrict (Nat.le_succ a) (deriv J t)) :=
        (restrictL (n := 2) (Nat.le_succ a)).contDiff.comp hdc
      simpa only [restrict_value] using ih hl
    have hJ' : ContDiff ℝ a J := hJ.of_le (by exact_mod_cast Nat.le_succ a)
    have hvX (i : Fin 2) :
        ContDiff ℝ a (fun p : ℝ × Coord 2 => value (differentiate i (J p.1)) p.2) :=
      ih ((differentiateL (n := 2) (a := a) i).contDiff.comp hJ')
    let dT : ℝ → Coord 2 → ℝ →L[ℝ] ℝ := fun t X =>
      (1 : ℝ →L[ℝ] ℝ).smulRight (value (deriv J t) X)
    let dX : ℝ → Coord 2 → Coord 2 →L[ℝ] ℝ := fun t X =>
      firstGradient (fun i => differentiate i (J t)) X
    have hT : ContDiff ℝ a (uncurry dT) :=
      (ContinuousLinearMap.smulRightL ℝ ℝ ℝ 1).contDiff.comp hvT
    have hX : ContDiff ℝ a (uncurry dX) := by
      change ContDiff ℝ a (fun p : ℝ × Coord 2 =>
        ∑ i : Fin 2, value (differentiate i (J p.1)) p.2 •
          (ContinuousLinearMap.proj i : Coord 2 →L[ℝ] ℝ))
      apply ContDiff.sum
      intro i _
      exact (hvX i).smul contDiff_const
    have hD : ContDiff ℝ a (fun p : ℝ × Coord 2 => (dT p.1 p.2).coprod (dX p.1 p.2)) := by
      apply contDiff_clm_apply_iff.mpr
      intro v
      change ContDiff ℝ a (fun p : ℝ × Coord 2 => dT p.1 p.2 v.1 + dX p.1 p.2 v.2)
      exact (hT.clm_apply contDiff_const).add (hX.clm_apply contDiff_const)
    apply contDiff_succ_iff_hasFDerivAt.mpr
    refine ⟨fun p : ℝ × Coord 2 => (dT p.1 p.2).coprod (dX p.1 p.2), hD, ?_⟩
    intro p
    apply HasStrictFDerivAt.hasFDerivAt
    apply hasStrictFDerivAt_uncurry_coprod (𝕜 := ℝ) (E₁ := ℝ) (E₂ := Coord 2)
      (F := ℝ) (f := fun t X => value (J t) X) (f₁ := dT) (f₂ := dX)
    · apply Eventually.of_forall
      intro r
      exact (hasDerivAt_value_curve ((hJ.differentiable (by simp) r.1).hasDerivAt) r.2).hasFDerivAt
    · apply Eventually.of_forall
      intro r
      exact hasFDerivAt_value (J r.1) r.2
    · exact hT.continuous.continuousAt
    · exact hX.continuous.continuousAt

end VelocityDetection.TailSpace.Jets
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_MildScalarContDiffScalar
attribute [-instance] _root_.OAI.VelocityDetection.PeriodicSpace.Jets.instNormedAddCommGroupSubtypeDataMemSubmoduleRealCompatibleJets _root_.OAI.VelocityDetection.PeriodicSpace.Jets.instNormedSpaceRealSubtypeDataMemSubmoduleCompatibleJets
attribute [-simp] _root_.OAI.VelocityDetection.JointCalculus.horizontalLinear_apply _root_.OAI.VelocityDetection.JointCalculus.projection_apply _root_.OAI.VelocityDetection.Observation.horizontal_join _root_.OAI.VelocityDetection.Observation.planeMass_lift _root_.OAI.VelocityDetection.PeriodicMild.PeriodicData.jets_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.averageL_apply _root_.OAI.VelocityDetection.PeriodicSpace.Jets.average_zero_scale _root_.OAI.VelocityDetection.PeriodicSpace.Jets.differentiate_average _root_.OAI.VelocityDetection.PeriodicSpace.Jets.differentiate_translate _root_.OAI.VelocityDetection.PeriodicSpace.Jets.evaluate_apply _root_.OAI.VelocityDetection.PeriodicSpace.Jets.glue_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_smul _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_zero _root_.OAI.VelocityDetection.PeriodicSpace.Jets.norm_translate _root_.OAI.VelocityDetection.PeriodicSpace.Jets.restrict_ofPeriodicCurve _root_.OAI.VelocityDetection.PeriodicSpace.Jets.restrict_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_entry _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_zero _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofPeriodicCurve _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofSmoothPeriodic _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofValue _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_product _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_smul _root_.OAI.VelocityDetection.PeriodicSpace.Jets.wordPartial_cons _root_.OAI.VelocityDetection.PeriodicSpace.Jets.wordPartial_nil _root_.OAI.VelocityDetection.PeriodicSpace.cover_add _root_.OAI.VelocityDetection.PeriodicSpace.cover_sub _root_.OAI.VelocityDetection.PeriodicSpace.cover_zero _root_.OAI.VelocityDetection.PeriodicSpace.mul_apply _root_.OAI.VelocityDetection.PeriodicSpace.norm_realLift _root_.OAI.VelocityDetection.PeriodicSpace.norm_translate _root_.OAI.VelocityDetection.PeriodicSpace.realLift_add _root_.OAI.VelocityDetection.PeriodicSpace.realLift_apply _root_.OAI.VelocityDetection.PeriodicSpace.realLift_neg _root_.OAI.VelocityDetection.PeriodicSpace.realLift_ofPeriodic _root_.OAI.VelocityDetection.PeriodicSpace.realLift_smul _root_.OAI.VelocityDetection.PeriodicSpace.realLift_sub _root_.OAI.VelocityDetection.PeriodicSpace.realLift_zero _root_.OAI.VelocityDetection.PeriodicSpace.translate_add _root_.OAI.VelocityDetection.PeriodicSpace.translate_apply _root_.OAI.VelocityDetection.PeriodicSpace.translate_zero _root_.OAI.VelocityDetection.Periodization.lattice_add _root_.OAI.VelocityDetection.Periodization.lattice_zero _root_.OAI.VelocityDetection.RoutingArray.driftData_scalar _root_.OAI.VelocityDetection.SmoothProfiles.impulseData_scalar
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection.MildScalar
open scoped BigOperators Topology ContDiff
open Set Function Filter
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ContDiff
open scoped Topology ContDiff BigOperators
open scoped Topology ContDiff ZeroAtInfty
open scoped Topology ContDiff ZeroAtInfty BigOperators
open scoped Topology
open TailSpace.Jets WeakVolterra SpatialCalculus
variable {ν : ℝ} (hν : 0 < ν) (W : Fin 2 → SupportedData) (g : SupportedData)

theorem contDiff_scalar (hg : ∀ t : ℝ, t ≤ 0 → ∀ X, g.scalar t X = 0) :
    ContDiff ℝ ∞ (uncurry (scalar hν W g)) := by
  apply contDiff_infty.mpr
  intro a
  have hh := contDiff_uncurry_value a (contDiff_globalJets_nat hν W g hg a a)
  simp only [value_globalJets] at hh
  convert hh using 1
  all_goals try with_reducible_and_instances rfl
  rfl

theorem value_timeGenerator (a : ℕ) (t : ℝ) (X : Coord 2) :
    value (timeGenerator hν W g a t) X =
      ν * laplacian (scalar hν W g) t X + g.scalar t X -
        ∑ i : Fin 2, partialD i (fun Y => (W i).scalar t Y * scalar hν W g t Y) X := by
  change evaluate X (ν • laplaceJet (globalJets hν W g (a+2) t) +
    (g.jets a t - ∑ i : Fin 2, differentiate i
      (product ((W i).jets (a+1) t) (globalJets hν W g (a+1) t)))) = _
  rw [map_add, map_smul, map_sub, map_sum]
  simp only [evaluate_apply, value_laplaceJet, value_globalJets,
    SupportedData.jets_value, value_differentiate, value_product]
  change ν * (∑ i : Fin 2, partialD i (partialD i (scalar hν W g t)) X) +
    (g.scalar t X - ∑ i : Fin 2, partialD i
      (fun Y => (W i).scalar t Y * scalar hν W g t Y) X) = _
  change ν * laplacian (scalar hν W g) t X + (g.scalar t X - _) = _
  ring

theorem timeD_scalar {t : ℝ} (ht : 0 ≤ t) (X : Coord 2) :
    timeD (scalar hν W g) t X = value (timeGenerator hν W g 0 t) X := by
  have hh : HasFDerivAt (evaluate X : E 0 →L[ℝ] ℝ) (evaluate X)
      (globalJets hν W g 0 t) :=
    ContinuousLinearMap.hasFDerivAt (𝕜 := ℝ) (E := E 0) (F := ℝ) (evaluate X)
  have hd := HasFDerivAt.comp_hasDerivWithinAt (𝕜 := ℝ) (F := E 0) (E := ℝ)
    (l := evaluate X) (l' := evaluate X) t hh
    (hasDerivWithinAt_globalJets hν W g 0 ht)
  exact hd.derivWithin (uniqueDiffOn_Ici (0:ℝ) t ht)

theorem scalar_conservation {t : ℝ} (ht : 0 ≤ t) (X : Coord 2) :
    timeD (scalar hν W g) t X +
      ∑ i : Fin 2, partialD i (fun Y => (W i).scalar t Y * scalar hν W g t Y) X =
        ν * laplacian (scalar hν W g) t X + g.scalar t X := by
  rw [timeD_scalar hν W g ht, value_timeGenerator]
  ring

theorem scalar_equation
    (hdiv : ∀ t : ℝ, 0 ≤ t → ∀ X, divergence (fun t X i => (W i).scalar t X) t X = 0)
    {t : ℝ} (ht : 0 ≤ t) (X : Coord 2) :
    timeD (scalar hν W g) t X +
      advection (fun t X i => (W i).scalar t X) (scalar hν W g) t X =
        ν * laplacian (scalar hν W g) t X + g.scalar t X := by
  have hw (i : Fin 2) : ContDiff ℝ ∞ ((W i).scalar t) :=
    (W i).smooth.comp (contDiff_const.prodMk contDiff_id)
  have hp (i : Fin 2) := partialD_mul i (f := (W i).scalar t) (g := scalar hν W g t)
    ((hw i).differentiable (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top))
    ((contDiff_scalar_space hν W g t).differentiable (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)) X
  have he : (∑ i : Fin 2, partialD i
      (fun Y => (W i).scalar t Y * scalar hν W g t Y) X) =
      advection (fun t X i => (W i).scalar t X) (scalar hν W g) t X := by
    simp only [hp, Finset.sum_add_distrib, ← Finset.sum_mul]
    change divergence (fun t X i => (W i).scalar t X) t X * scalar hν W g t X +
      advection (fun t X i => (W i).scalar t X) (scalar hν W g) t X = _
    rw [hdiv t ht X, zero_mul, zero_add]
  exact he ▸ scalar_conservation hν W g ht X

@[simp] theorem scalar_zero (X : Coord 2) : scalar hν W g 0 X = 0 := by
  simp only [scalar, globalJets_zero]
  rfl

private theorem entryTail_hasDerivWithinAt (k : ℕ) (w : Fin k → Fin 2)
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun r => entryTailL k (le_refl k) w (globalJets hν W g k r))
      (entryTailL k (le_refl k) w (timeGenerator hν W g k t)) (Ici 0) t := by
  exact clm_derivWithin (A := E k) (B := TailSpace.compatible 2) (entryTailL k (le_refl k) w)
    (hasDerivWithinAt_globalJets hν W g k ht)

theorem wordPartial_C1Tails (k : ℕ) (w : Fin k → Fin 2) :
    TailSpace.C1Tails (fun t => wordPartial w (scalar hν W g t)) := by
  let F : ℝ → TailSpace.compatible 2 := fun t => entryTailL k (le_refl k) w (globalJets hν W g k t)
  let G : ℝ → TailSpace.compatible 2 := fun t => entryTailL k (le_refl k) w (timeGenerator hν W g k t)
  have hF : Continuous F := (entryTailL k (le_refl k) w).continuous.comp (continuous_globalJets hν W g k)
  have hG : Continuous G := (entryTailL k (le_refl k) w).continuous.comp (continuous_timeGenerator hν W g k)
  refine ⟨F, G, hF.continuousOn, hG.continuousOn, ?_, ?_⟩
  · intro t X
    change (entry (globalJets hν W g k t) k (le_refl k) w).val.1 X = _
    rw [congrFun (entry_eq_wordPartial _ k (le_refl k) w) X, value_globalJets]
  · intro t ht
    exact entryTail_hasDerivWithinAt hν W g k w ht

theorem scalar_D_Tails (i : Fin 2) :
    TailSpace.ContinuousTails (spatialD i (scalar hν W g)) := by
  have hh := (wordPartial_C1Tails hν W g 1 (fun _ => i)).continuous
  simp only [wordPartial] at hh
  convert hh using 1
  all_goals try with_reducible_and_instances rfl
  rfl

theorem scalar_DD_Tails (i j : Fin 2) :
    TailSpace.ContinuousTails (spatialD j (spatialD i (scalar hν W g))) := by
  have hh := (wordPartial_C1Tails hν W g 2 ![j,i]).continuous
  simp only [wordPartial, Matrix.cons_val_zero, Fin.tail_def, Matrix.cons_val_succ] at hh
  convert hh using 1
  all_goals try with_reducible_and_instances rfl
  rfl

end VelocityDetection.MildScalar
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_ParabolicComparison
attribute [-instance] _root_.OAI.VelocityDetection.TailSpace.Jets.instCompleteSpaceSubtypeDataMemSubmoduleRealCompatibleJets _root_.OAI.VelocityDetection.TailSpace.Jets.instNormedAddCommGroupSubtypeDataMemSubmoduleRealCompatibleJets _root_.OAI.VelocityDetection.TailSpace.Jets.instNormedSpaceRealSubtypeDataMemSubmoduleCompatibleJets _root_.OAI.VelocityDetection.TailSpace.instCompleteSpaceSubtypeProdZeroAtInftyContinuousMapCoordRealAEEqFunVolumeMemAddSubgroupLpOfNatENNRealSubmoduleCompatible
attribute [-simp] _root_.OAI.VelocityDetection.Cylinder.join_split _root_.OAI.VelocityDetection.HeatKernels.integral_kernel _root_.OAI.VelocityDetection.HeatKernels.integral_normal _root_.OAI.VelocityDetection.HeatKernels.normal_two_neg _root_.OAI.VelocityDetection.JointCalculus.horizontalLinear_apply _root_.OAI.VelocityDetection.JointCalculus.projection_apply _root_.OAI.VelocityDetection.MildScalar.SupportedData.curve_apply _root_.OAI.VelocityDetection.MildScalar.SupportedData.jets_value _root_.OAI.VelocityDetection.MildScalar.SupportedData.restrict_jets _root_.OAI.VelocityDetection.MildScalar.driftKernel_apply _root_.OAI.VelocityDetection.MildScalar.extend_lowerCurve _root_.OAI.VelocityDetection.MildScalar.globalJets_clamp _root_.OAI.VelocityDetection.MildScalar.globalJets_nonpos _root_.OAI.VelocityDetection.MildScalar.globalJets_zero _root_.OAI.VelocityDetection.MildScalar.lowerCurve_apply _root_.OAI.VelocityDetection.MildScalar.restrict_driftKernel _root_.OAI.VelocityDetection.MildScalar.restrict_globalJets _root_.OAI.VelocityDetection.MildScalar.restrict_pdeSource _root_.OAI.VelocityDetection.MildScalar.restrict_sourceCurve _root_.OAI.VelocityDetection.MildScalar.scalar_zero _root_.OAI.VelocityDetection.MildScalar.shortCurve_apply _root_.OAI.VelocityDetection.MildScalar.timeGenerator_nonpos _root_.OAI.VelocityDetection.MildScalar.valueTailL_apply _root_.OAI.VelocityDetection.Observation.horizontal_join _root_.OAI.VelocityDetection.Observation.planeMass_lift _root_.OAI.VelocityDetection.PeriodicMild.PeriodicData.jets_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.averageL_apply _root_.OAI.VelocityDetection.PeriodicSpace.Jets.average_zero_scale _root_.OAI.VelocityDetection.PeriodicSpace.Jets.differentiate_average _root_.OAI.VelocityDetection.PeriodicSpace.Jets.differentiate_translate _root_.OAI.VelocityDetection.PeriodicSpace.Jets.evaluate_apply _root_.OAI.VelocityDetection.PeriodicSpace.Jets.glue_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_smul _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_zero _root_.OAI.VelocityDetection.PeriodicSpace.Jets.norm_translate _root_.OAI.VelocityDetection.PeriodicSpace.Jets.restrict_ofPeriodicCurve _root_.OAI.VelocityDetection.PeriodicSpace.Jets.restrict_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_entry _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_zero _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofPeriodicCurve _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofSmoothPeriodic _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofValue _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_product _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_smul _root_.OAI.VelocityDetection.PeriodicSpace.Jets.wordPartial_cons _root_.OAI.VelocityDetection.PeriodicSpace.Jets.wordPartial_nil _root_.OAI.VelocityDetection.PeriodicSpace.cover_add _root_.OAI.VelocityDetection.PeriodicSpace.cover_sub _root_.OAI.VelocityDetection.PeriodicSpace.cover_zero _root_.OAI.VelocityDetection.PeriodicSpace.mul_apply _root_.OAI.VelocityDetection.PeriodicSpace.norm_realLift _root_.OAI.VelocityDetection.PeriodicSpace.norm_translate _root_.OAI.VelocityDetection.PeriodicSpace.realLift_add _root_.OAI.VelocityDetection.PeriodicSpace.realLift_apply _root_.OAI.VelocityDetection.PeriodicSpace.realLift_neg _root_.OAI.VelocityDetection.PeriodicSpace.realLift_ofPeriodic _root_.OAI.VelocityDetection.PeriodicSpace.realLift_smul _root_.OAI.VelocityDetection.PeriodicSpace.realLift_sub _root_.OAI.VelocityDetection.PeriodicSpace.realLift_zero _root_.OAI.VelocityDetection.PeriodicSpace.translate_add _root_.OAI.VelocityDetection.PeriodicSpace.translate_apply _root_.OAI.VelocityDetection.PeriodicSpace.translate_zero _root_.OAI.VelocityDetection.Periodization.lattice_add _root_.OAI.VelocityDetection.Periodization.lattice_zero _root_.OAI.VelocityDetection.RoutingArray.driftData_scalar _root_.OAI.VelocityDetection.SmoothProfiles.impulseData_scalar _root_.OAI.VelocityDetection.TailSpace.Jets.averageL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.average_zero_scale _root_.OAI.VelocityDetection.TailSpace.Jets.differentiateL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_average _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_entry _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_heat _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_translate _root_.OAI.VelocityDetection.TailSpace.Jets.entry_ofSmoothCompact _root_.OAI.VelocityDetection.TailSpace.Jets.evaluate_apply _root_.OAI.VelocityDetection.TailSpace.Jets.glue_value _root_.OAI.VelocityDetection.TailSpace.Jets.gradient_add _root_.OAI.VelocityDetection.TailSpace.Jets.gradient_smul _root_.OAI.VelocityDetection.TailSpace.Jets.gradient_zero _root_.OAI.VelocityDetection.TailSpace.Jets.heatExtension_of_nonneg _root_.OAI.VelocityDetection.TailSpace.Jets.heat_zero _root_.OAI.VelocityDetection.TailSpace.Jets.laplaceL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.laplace_heat _root_.OAI.VelocityDetection.TailSpace.Jets.norm_translate _root_.OAI.VelocityDetection.TailSpace.Jets.productL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.restrictL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_average _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_differentiate _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_entry _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_heat _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_heatGradient _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_laplace _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_product _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_restrict _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_value _root_.OAI.VelocityDetection.TailSpace.Jets.translate_add _root_.OAI.VelocityDetection.TailSpace.Jets.translate_entry _root_.OAI.VelocityDetection.TailSpace.Jets.translate_value _root_.OAI.VelocityDetection.TailSpace.Jets.translate_zero _root_.OAI.VelocityDetection.TailSpace.Jets.value_add _root_.OAI.VelocityDetection.TailSpace.Jets.value_ofSmoothCompact _root_.OAI.VelocityDetection.TailSpace.Jets.value_ofSupportedCurve _root_.OAI.VelocityDetection.TailSpace.Jets.value_ofValue _root_.OAI.VelocityDetection.TailSpace.Jets.value_product _root_.OAI.VelocityDetection.TailSpace.Jets.value_smul _root_.OAI.VelocityDetection.TailSpace.Jets.wordPartial_cons _root_.OAI.VelocityDetection.TailSpace.Jets.wordPartial_nil _root_.OAI.VelocityDetection.TailSpace.eval_apply _root_.OAI.VelocityDetection.TailSpace.mul_apply _root_.OAI.VelocityDetection.TailSpace.norm_translate _root_.OAI.VelocityDetection.TailSpace.ofCompact_apply _root_.OAI.VelocityDetection.TailSpace.toC0_apply _root_.OAI.VelocityDetection.TailSpace.toL1_apply _root_.OAI.VelocityDetection.TailSpace.translate_add _root_.OAI.VelocityDetection.TailSpace.translate_apply _root_.OAI.VelocityDetection.TailSpace.translate_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection.ParabolicComparison
open scoped BigOperators Topology ContDiff
open Set Function Filter
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ContDiff
open scoped Topology ContDiff BigOperators

theorem second_deriv_nonneg {f : ℝ → ℝ} {x : ℝ}
    (hmin : IsLocalMin f x) (hc : ContinuousAt f x) : 0 ≤ deriv (deriv f) x := by
  by_contra hn
  have hneg : deriv (deriv f) x < 0 := lt_of_not_ge hn
  have hmax := isLocalMax_of_deriv_deriv_neg hneg hmin.deriv_eq_zero hc
  have heq : f =ᶠ[𝓝 x] (fun _ => f x) := by
    filter_upwards [hmin, hmax] with y hy₁ hy₂
    exact le_antisymm hy₂ hy₁
  have hz : deriv (deriv f) x = 0 := by
    simpa only [deriv_const', deriv_const] using heq.deriv.deriv_eq
  linarith

theorem deriv_nonpos_at_past_min {f : ℝ → ℝ} {t f' : ℝ} (ht : 0 < t)
    (hf : HasDerivAt f f' t) (hmin : ∀ s ∈ Icc 0 t, f t ≤ f s) : f' ≤ 0 := by
  apply le_of_tendsto (hf.tendsto_slope.mono_left (nhdsLT_le_nhdsNE t))
  filter_upwards [nhdsWithin_le_nhds (eventually_gt_nhds ht), self_mem_nhdsWithin] with s hs hs'
  change s < t at hs'
  have ha := hmin s ⟨hs.le, hs'.le⟩
  rw [slope_def_field]
  exact div_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ha) (sub_nonpos.mpr hs'.le)

end VelocityDetection.ParabolicComparison
end

noncomputable section
namespace VelocityDetection.ParabolicComparison
open scoped BigOperators Topology ContDiff
open Set Function Filter
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ContDiff
open scoped Topology ContDiff BigOperators
open scoped ZeroAtInfty

theorem compact_C0_uniform_tails {E : Type*} [TopologicalSpace E]
    {S : Set C₀(E, ℝ)} (hS : IsCompact S) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : Set E, IsCompact K ∧ ∀ f ∈ S, ∀ X ∉ K, |f X| < ε := by
  classical
  obtain ⟨A, _, hA, hcover⟩ := hS.finite_cover_balls (half_pos hε)
  have ht (f : C₀(E, ℝ)) : ∃ K : Set E, IsCompact K ∧
      ∀ X ∉ K, |f X| < ε / 2 := by
    have hh := Metric.tendsto_nhds.mp (zero_at_infty f) (ε / 2) (half_pos hε)
    obtain ⟨K, hK, hKsub⟩ := Filter.mem_cocompact.mp hh
    refine ⟨K, hK, fun X hX => ?_⟩
    simpa only [Set.mem_ofPred_eq, Real.dist_eq, sub_zero] using hKsub hX
  choose K hK htail using ht
  refine ⟨⋃ f ∈ A, K f, hA.isCompact_biUnion (fun f _ => hK f), ?_⟩
  intro f hf X hX
  obtain ⟨g, hg, hfg⟩ := mem_iUnion₂.mp (hcover hf)
  have hXg : X ∉ K g := fun hh => hX (mem_iUnion₂.mpr ⟨g, hg, hh⟩)
  have hdist : dist (f X) (g X) < ε / 2 :=
    (BoundedContinuousFunction.dist_coe_le_dist X).trans_lt (Metric.mem_ball.mp hfg)
  have hgt := htail g X hXg
  calc
    |f X| = |f X - g X + g X| := by rw [sub_add_cancel]
    _ ≤ |f X - g X| + |g X| := abs_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add hdist hgt
    _ = ε := add_halves ε

theorem uniformTails_of_continuous_C0 {n : ℕ} (ρ : ℝ → C₀(Coord n, ℝ))
    (hρ : ContinuousOn ρ (Ici 0)) :
    UniformTails (fun t X => ρ t X) := by
  intro T hT ε hε
  obtain ⟨K, hK, ht⟩ := compact_C0_uniform_tails
    (isCompact_Icc.image_of_continuousOn (hρ.mono (fun _ ht => ht.1))) hε
  exact ⟨K, hK, fun t ht' X hX => ht (ρ t) (mem_image_of_mem ρ ht') X hX⟩

theorem spatialD_twice_eq_deriv {n : ℕ} (ρ : ScalarField n) (i : Fin n)
    (t : ℝ) (X : Coord n) :
    spatialD i (spatialD i ρ) t X =
      deriv (deriv (fun s => ρ t (update X i s))) (X i) := by
  simp only [spatialD, update_idem, update_self]

theorem spatial_minimum {n : ℕ} {ρ : ScalarField n} {t : ℝ} {X : Coord n}
    (hρ : Continuous (ρ t)) (hmin : ∀ Y, ρ t X ≤ ρ t Y) :
    (∀ i, spatialD i ρ t X = 0) ∧ 0 ≤ laplacian ρ t X := by
  have hm (i : Fin n) : IsLocalMin (fun s => ρ t (update X i s)) (X i) := by
    apply Filter.Eventually.of_forall
    intro s
    simpa only [update_eq_self] using hmin (update X i s)
  refine ⟨fun i => (hm i).deriv_eq_zero, ?_⟩
  unfold laplacian
  apply Finset.sum_nonneg
  intro i _
  rw [spatialD_twice_eq_deriv]
  exact second_deriv_nonneg (hm i) (hρ.comp (by fun_prop : Continuous (fun s => update X i s))).continuousAt

theorem nonnegative_of_uniformTails {n : ℕ} {ν : ℝ} {a : VectorField n}
    {g ρ : ScalarField n} (hν : 0 ≤ ν) (hρ : ContDiff ℝ 2 (uncurry ρ))
    (heq : ∀ t, 0 ≤ t → ∀ X,
      deriv (fun s => ρ s X) t + advection a ρ t X = ν * laplacian ρ t X + g t X)
    (hinit : ∀ X, 0 ≤ ρ 0 X) (hg : ∀ t, 0 ≤ t → ∀ X, 0 ≤ g t X)
    (htails : UniformTails ρ) : ∀ t, 0 ≤ t → ∀ X, 0 ≤ ρ t X := by
  intro T hT X
  by_contra hneg
  have hvneg : ρ T X < 0 := lt_of_not_ge hneg
  let ε : ℝ := -ρ T X / (2 * (1 + T))
  have hε : 0 < ε := div_pos (neg_pos.mpr hvneg) (by linarith)
  have hmul : ε * (1 + T) = -ρ T X / 2 := by
    dsimp [ε]
    field_simp
  let v : ℝ × Coord n → ℝ := fun q => ρ q.1 q.2 + ε * (1 + q.1)
  have hv : v (T, X) < 0 := by
    dsimp [v]
    rw [hmul]
    linarith
  obtain ⟨K, hK, houtside⟩ := htails T hT ε hε
  let K' := insert X K
  have hK' : IsCompact K' := hK.insert X
  have hvc : Continuous v := hρ.continuous.add
    (continuous_const.mul (continuous_const.add continuous_fst))
  obtain ⟨q, hq, hmin⟩ := (isCompact_Icc.prod hK').exists_isMinOn
    ⟨(T, X), ⟨⟨hT, le_rfl⟩, mem_insert X K⟩⟩ hvc.continuousOn
  have hqneg : v q < 0 := (hmin ⟨⟨hT, le_rfl⟩, mem_insert X K⟩).trans_lt hv
  have ht0 : 0 < q.1 := by
    apply lt_of_le_of_ne hq.1.1
    intro he
    have hh := hinit q.2
    have he' : q.1 = 0 := he.symm
    dsimp [v] at hqneg
    rw [he'] at hqneg
    nlinarith
  have hminX : ∀ Y, ρ q.1 q.2 ≤ ρ q.1 Y := by
    intro Y
    have hh : v q ≤ v (q.1, Y) := by
      by_cases hY : Y ∈ K'
      · exact hmin ⟨hq.1, hY⟩
      · have hYK : Y ∉ K := fun h => hY (mem_insert_of_mem X h)
        have hsmall := houtside q.1 hq.1 Y hYK
        have hlow : -ε < ρ q.1 Y := (abs_lt.mp hsmall).1
        have hpos : 0 < v (q.1, Y) := by
          dsimp [v]
          nlinarith [mul_nonneg hε.le hq.1.1]
        exact hqneg.le.trans hpos.le
    dsimp [v] at hh
    linarith
  have hρq : Continuous (ρ q.1) :=
    hρ.continuous.comp (continuous_const.prodMk continuous_id)
  obtain ⟨hgrad, hlap⟩ := spatial_minimum hρq hminX
  have hadv : advection a ρ q.1 q.2 = 0 := by
    simp only [advection, hgrad, mul_zero, Finset.sum_const_zero]
  have htime : HasDerivAt (fun s => v (s, q.2))
      (deriv (fun s => ρ s q.2) q.1 + ε) q.1 := by
    have hd : Differentiable ℝ (fun s => ρ s q.2) :=
      (hρ.comp (contDiff_id.prodMk contDiff_const)).differentiable (by norm_num)
    have heps := (((hasDerivAt_const q.1 (1 : ℝ)).add (hasDerivAt_id q.1)).const_mul ε)
    simpa only [v, Pi.add_def, id_eq, zero_add, mul_one] using (hd q.1).hasDerivAt.add heps
  have htimemin : ∀ s ∈ Icc 0 q.1, v (q.1, q.2) ≤ v (s, q.2) := by
    intro s hs
    exact hmin ⟨⟨hs.1, hs.2.trans hq.1.2⟩, hq.2⟩
  have hnonpos := deriv_nonpos_at_past_min ht0 htime htimemin
  have hpde := heq q.1 ht0.le q.2
  rw [hadv] at hpde
  have hsource := hg q.1 ht0.le q.2
  nlinarith [mul_nonneg hν hlap]

theorem nonnegative_of_continuous_C0 {n : ℕ} {ν : ℝ} {a : VectorField n}
    {g : ScalarField n} (ρ : ℝ → C₀(Coord n, ℝ)) (hν : 0 ≤ ν)
    (hc : ContinuousOn ρ (Ici 0))
    (hρ : ContDiff ℝ 2 (fun q : ℝ × Coord n => ρ q.1 q.2))
    (heq : ∀ t, 0 ≤ t → ∀ X,
      deriv (fun s => ρ s X) t + advection a (fun s Y => ρ s Y) t X =
        ν * laplacian (fun s Y => ρ s Y) t X + g t X)
    (hinit : ∀ X, 0 ≤ ρ 0 X) (hg : ∀ t, 0 ≤ t → ∀ X, 0 ≤ g t X) :
    ∀ t, 0 ≤ t → ∀ X, 0 ≤ ρ t X :=
  nonnegative_of_uniformTails hν hρ heq hinit hg (uniformTails_of_continuous_C0 ρ hc)

end VelocityDetection.ParabolicComparison
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_SpatialIntegration
attribute [-instance] _root_.OAI.VelocityDetection.TailSpace.Jets.instCompleteSpaceSubtypeDataMemSubmoduleRealCompatibleJets _root_.OAI.VelocityDetection.TailSpace.Jets.instNormedAddCommGroupSubtypeDataMemSubmoduleRealCompatibleJets _root_.OAI.VelocityDetection.TailSpace.Jets.instNormedSpaceRealSubtypeDataMemSubmoduleCompatibleJets _root_.OAI.VelocityDetection.TailSpace.instCompleteSpaceSubtypeProdZeroAtInftyContinuousMapCoordRealAEEqFunVolumeMemAddSubgroupLpOfNatENNRealSubmoduleCompatible
attribute [-simp] _root_.OAI.VelocityDetection.Cylinder.join_split _root_.OAI.VelocityDetection.HeatKernels.integral_kernel _root_.OAI.VelocityDetection.HeatKernels.integral_normal _root_.OAI.VelocityDetection.HeatKernels.normal_two_neg _root_.OAI.VelocityDetection.JointCalculus.horizontalLinear_apply _root_.OAI.VelocityDetection.JointCalculus.projection_apply _root_.OAI.VelocityDetection.MildScalar.SupportedData.curve_apply _root_.OAI.VelocityDetection.MildScalar.SupportedData.jets_value _root_.OAI.VelocityDetection.MildScalar.SupportedData.restrict_jets _root_.OAI.VelocityDetection.MildScalar.driftKernel_apply _root_.OAI.VelocityDetection.MildScalar.extend_lowerCurve _root_.OAI.VelocityDetection.MildScalar.globalJets_clamp _root_.OAI.VelocityDetection.MildScalar.globalJets_nonpos _root_.OAI.VelocityDetection.MildScalar.globalJets_zero _root_.OAI.VelocityDetection.MildScalar.lowerCurve_apply _root_.OAI.VelocityDetection.MildScalar.restrict_driftKernel _root_.OAI.VelocityDetection.MildScalar.restrict_globalJets _root_.OAI.VelocityDetection.MildScalar.restrict_pdeSource _root_.OAI.VelocityDetection.MildScalar.restrict_sourceCurve _root_.OAI.VelocityDetection.MildScalar.scalar_zero _root_.OAI.VelocityDetection.MildScalar.shortCurve_apply _root_.OAI.VelocityDetection.MildScalar.timeGenerator_nonpos _root_.OAI.VelocityDetection.MildScalar.valueTailL_apply _root_.OAI.VelocityDetection.Observation.horizontal_join _root_.OAI.VelocityDetection.Observation.planeMass_lift _root_.OAI.VelocityDetection.PeriodicMild.PeriodicData.jets_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.averageL_apply _root_.OAI.VelocityDetection.PeriodicSpace.Jets.average_zero_scale _root_.OAI.VelocityDetection.PeriodicSpace.Jets.differentiate_average _root_.OAI.VelocityDetection.PeriodicSpace.Jets.differentiate_translate _root_.OAI.VelocityDetection.PeriodicSpace.Jets.evaluate_apply _root_.OAI.VelocityDetection.PeriodicSpace.Jets.glue_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_smul _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_zero _root_.OAI.VelocityDetection.PeriodicSpace.Jets.norm_translate _root_.OAI.VelocityDetection.PeriodicSpace.Jets.restrict_ofPeriodicCurve _root_.OAI.VelocityDetection.PeriodicSpace.Jets.restrict_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_entry _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_zero _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofPeriodicCurve _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofSmoothPeriodic _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofValue _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_product _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_smul _root_.OAI.VelocityDetection.PeriodicSpace.Jets.wordPartial_cons _root_.OAI.VelocityDetection.PeriodicSpace.Jets.wordPartial_nil _root_.OAI.VelocityDetection.PeriodicSpace.cover_add _root_.OAI.VelocityDetection.PeriodicSpace.cover_sub _root_.OAI.VelocityDetection.PeriodicSpace.cover_zero _root_.OAI.VelocityDetection.PeriodicSpace.mul_apply _root_.OAI.VelocityDetection.PeriodicSpace.norm_realLift _root_.OAI.VelocityDetection.PeriodicSpace.norm_translate _root_.OAI.VelocityDetection.PeriodicSpace.realLift_add _root_.OAI.VelocityDetection.PeriodicSpace.realLift_apply _root_.OAI.VelocityDetection.PeriodicSpace.realLift_neg _root_.OAI.VelocityDetection.PeriodicSpace.realLift_ofPeriodic _root_.OAI.VelocityDetection.PeriodicSpace.realLift_smul _root_.OAI.VelocityDetection.PeriodicSpace.realLift_sub _root_.OAI.VelocityDetection.PeriodicSpace.realLift_zero _root_.OAI.VelocityDetection.PeriodicSpace.translate_add _root_.OAI.VelocityDetection.PeriodicSpace.translate_apply _root_.OAI.VelocityDetection.PeriodicSpace.translate_zero _root_.OAI.VelocityDetection.Periodization.lattice_add _root_.OAI.VelocityDetection.Periodization.lattice_zero _root_.OAI.VelocityDetection.RoutingArray.driftData_scalar _root_.OAI.VelocityDetection.SmoothProfiles.impulseData_scalar _root_.OAI.VelocityDetection.TailSpace.Jets.averageL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.average_zero_scale _root_.OAI.VelocityDetection.TailSpace.Jets.differentiateL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_average _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_entry _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_heat _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_translate _root_.OAI.VelocityDetection.TailSpace.Jets.entry_ofSmoothCompact _root_.OAI.VelocityDetection.TailSpace.Jets.evaluate_apply _root_.OAI.VelocityDetection.TailSpace.Jets.glue_value _root_.OAI.VelocityDetection.TailSpace.Jets.gradient_add _root_.OAI.VelocityDetection.TailSpace.Jets.gradient_smul _root_.OAI.VelocityDetection.TailSpace.Jets.gradient_zero _root_.OAI.VelocityDetection.TailSpace.Jets.heatExtension_of_nonneg _root_.OAI.VelocityDetection.TailSpace.Jets.heat_zero _root_.OAI.VelocityDetection.TailSpace.Jets.laplaceL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.laplace_heat _root_.OAI.VelocityDetection.TailSpace.Jets.norm_translate _root_.OAI.VelocityDetection.TailSpace.Jets.productL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.restrictL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_average _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_differentiate _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_entry _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_heat _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_heatGradient _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_laplace _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_product _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_restrict _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_value _root_.OAI.VelocityDetection.TailSpace.Jets.translate_add _root_.OAI.VelocityDetection.TailSpace.Jets.translate_entry _root_.OAI.VelocityDetection.TailSpace.Jets.translate_value _root_.OAI.VelocityDetection.TailSpace.Jets.translate_zero _root_.OAI.VelocityDetection.TailSpace.Jets.value_add _root_.OAI.VelocityDetection.TailSpace.Jets.value_ofSmoothCompact _root_.OAI.VelocityDetection.TailSpace.Jets.value_ofSupportedCurve _root_.OAI.VelocityDetection.TailSpace.Jets.value_ofValue _root_.OAI.VelocityDetection.TailSpace.Jets.value_product _root_.OAI.VelocityDetection.TailSpace.Jets.value_smul _root_.OAI.VelocityDetection.TailSpace.Jets.wordPartial_cons _root_.OAI.VelocityDetection.TailSpace.Jets.wordPartial_nil _root_.OAI.VelocityDetection.TailSpace.eval_apply _root_.OAI.VelocityDetection.TailSpace.mul_apply _root_.OAI.VelocityDetection.TailSpace.norm_translate _root_.OAI.VelocityDetection.TailSpace.ofCompact_apply _root_.OAI.VelocityDetection.TailSpace.toC0_apply _root_.OAI.VelocityDetection.TailSpace.toL1_apply _root_.OAI.VelocityDetection.TailSpace.translate_add _root_.OAI.VelocityDetection.TailSpace.translate_apply _root_.OAI.VelocityDetection.TailSpace.translate_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection.SpatialCalculus
open scoped BigOperators Topology ContDiff
open Set Function Filter
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ContDiff
open scoped Topology ContDiff BigOperators

theorem integral_partialD_eq_zero {n : ℕ} (i : Fin n) {f : Coord n → ℝ}
    (hf : Differentiable ℝ f) (hfi : Integrable f) (hdi : Integrable (partialD i f)) :
    (∫ X, partialD i f X) = 0 := by
  have hdi' : Integrable (fun X => fderiv ℝ f X (Pi.single i 1)) := by
    change Integrable (fun X => partialD i f X) at hdi
    simpa only [partialD_eq_fderiv i hf] using hdi
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (f := fun _ : Coord n => (1 : ℝ)) (g := f) (v := Pi.single i 1)
    (by simp)
    (by simpa using hdi') (by simpa using hfi)
    (fun _ _ => differentiableAt_const 1) (fun X _ => hf X)
  simpa only [partialD_eq_fderiv i hf, fderiv_const_apply, zero_apply,
    one_mul, zero_mul, integral_zero, neg_zero] using h

theorem integral_laplacian_eq_zero {n : ℕ} {f : Coord n → ℝ}
    (hf : ContDiff ℝ 2 f)
    (hi : ∀ i, Integrable (partialD i f))
    (hii : ∀ i, Integrable (partialD i (partialD i f))) :
    (∫ X, laplacian (fun _ => f) 0 X) = 0 := by
  change (∫ X, ∑ i, partialD i (partialD i f) X) = 0
  rw [integral_finsetSum _ (fun i _ => hii i)]
  simp_rw [integral_partialD_eq_zero _
    ((contDiff_partialD _ hf).differentiable (by norm_num)) (hi _) (hii _)]
  simp

theorem integral_transport_eq_zero {n : ℕ} {f : Coord n → ℝ} {a : Coord n → Coord n}
    (hf : ContDiff ℝ 1 f) (ha : ∀ i, ContDiff ℝ 1 (fun X => a X i))
    (hac : ∀ i, HasCompactSupport (fun X => a X i))
    (hdiv : ∀ X, (∑ i, partialD i (fun Y => a Y i) X) = 0) :
    (∫ X, ∑ i, a X i * partialD i f X) = 0 := by
  have hi (i : Fin n) : Integrable (fun X => a X i * partialD i f X) :=
    ((ha i).continuous.mul (continuous_partialD i hf)).integrable_of_hasCompactSupport
      (hac i).mul_right
  have hi' (i : Fin n) : Integrable (fun X => partialD i (fun Y => a Y i) X * f X) :=
    ((continuous_partialD i (ha i)).mul hf.continuous).integrable_of_hasCompactSupport
      (compactSupport_partialD i ((ha i).differentiable (by norm_num)) (hac i)).mul_right
  calc
    _ = ∑ i, ∫ X, a X i * partialD i f X := integral_finsetSum _ (fun i _ => hi i)
    _ = -∑ i, ∫ X, partialD i (fun Y => a Y i) X * f X := by
      simp only [integral_mul_partialD _ (ha _) hf (hac _), Finset.sum_neg_distrib]
    _ = -(∫ X, (∑ i, partialD i (fun Y => a Y i) X) * f X) := by
      simp only [Finset.sum_mul, integral_finsetSum _ (fun i _ => hi' i)]
    _ = 0 := by simp only [hdiv, zero_mul, integral_zero, neg_zero]

theorem scalar_mass_rate {n : ℕ} {f r g : Coord n → ℝ} {a : Coord n → Coord n} {ν : ℝ}
    (hf : ContDiff ℝ 2 f)
    (hi : ∀ i, Integrable (partialD i f))
    (hii : ∀ i, Integrable (partialD i (partialD i f)))
    (hg : Integrable g) (ha : ∀ i, ContDiff ℝ 1 (fun X => a X i))
    (hac : ∀ i, HasCompactSupport (fun X => a X i))
    (hdiv : ∀ X, (∑ i, partialD i (fun Y => a Y i) X) = 0)
    (heq : ∀ X, r X + (∑ i, a X i * partialD i f X) =
      ν * laplacian (fun _ => f) 0 X + g X) :
    (∫ X, r X) = ∫ X, g X := by
  have hd : Integrable (fun X => laplacian (fun _ => f) 0 X) :=
    integrable_finsetSum _ (fun i _ => hii i)
  have ht : Integrable (fun X => ∑ i, a X i * partialD i f X) :=
    integrable_finsetSum _ (fun i _ =>
      ((ha i).continuous.mul (continuous_partialD i (hf.of_le (by norm_num))))
        |>.integrable_of_hasCompactSupport (hac i).mul_right)
  have hr : r = fun X => ν * laplacian (fun _ => f) 0 X + g X -
      (∑ i, a X i * partialD i f X) := funext (fun X => by linarith [heq X])
  rw [hr, integral_sub (f := fun X => ν * laplacian (fun _ => f) 0 X + g X)
    ((hd.const_mul ν).add hg) ht,
    integral_add (hd.const_mul ν) hg, integral_const_mul,
    integral_laplacian_eq_zero hf hi hii,
    integral_transport_eq_zero (hf.of_le (by norm_num)) ha hac hdiv]
  ring

end VelocityDetection.SpatialCalculus
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_ScalarMass
attribute [-instance] _root_.OAI.VelocityDetection.PeriodicSpace.Jets.instNormedAddCommGroupSubtypeDataMemSubmoduleRealCompatibleJets _root_.OAI.VelocityDetection.TailSpace.Jets.instCompleteSpaceSubtypeDataMemSubmoduleRealCompatibleJets _root_.OAI.VelocityDetection.TailSpace.Jets.instNormedAddCommGroupSubtypeDataMemSubmoduleRealCompatibleJets _root_.OAI.VelocityDetection.TailSpace.Jets.instNormedSpaceRealSubtypeDataMemSubmoduleCompatibleJets _root_.OAI.VelocityDetection.TailSpace.instCompleteSpaceSubtypeProdZeroAtInftyContinuousMapCoordRealAEEqFunVolumeMemAddSubgroupLpOfNatENNRealSubmoduleCompatible
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection.ScalarMass
open scoped BigOperators Topology ContDiff
open Set Function Filter
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ContDiff
open scoped Topology ContDiff BigOperators

theorem integralCLM_eq {n : ℕ} (r : Lp ℝ 1 (volume : Measure (Coord n))) :
    L1.integralCLM r = ∫ X, r X := by
  rw [← L1.integral_eq, L1.integral_eq_integral]

theorem hasDerivWithinAt_integral {n : ℕ} {ρ dρ : ScalarField n} {t : ℝ}
    {r : ℝ → Lp ℝ 1 (volume : Measure (Coord n))}
    {dr : Lp ℝ 1 (volume : Measure (Coord n))}
    (heq : ∀ s, (fun X => r s X) =ᵐ[volume] ρ s)
    (hdeq : (fun X => dr X) =ᵐ[volume] dρ t)
    (hd : HasDerivWithinAt r dr (Ici 0) t) :
    HasDerivWithinAt (fun s => ∫ X, ρ s X) (∫ X, dρ t X) (Ici 0) t := by
  have hh := (L1.integralCLM (α := Coord n) (E := ℝ) (μ := volume)).hasFDerivAt.comp_hasDerivWithinAt t hd
  have hval (s : ℝ) : L1.integralCLM (r s) = ∫ X, ρ s X :=
    (integralCLM_eq (r s)).trans (integral_congr_ae (heq s))
  have hdval : L1.integralCLM dr = ∫ X, dρ t X :=
    (integralCLM_eq dr).trans (integral_congr_ae hdeq)
  simpa only [Function.comp_def, hval, hdval] using hh

theorem mass_eq_primitive {n : ℕ} {ν : ℝ} {a : VectorField n} {g ρ : ScalarField n}
    {r dr : ℝ → Lp ℝ 1 (volume : Measure (Coord n))} {M : ℝ → ℝ}
    (hρ : ContDiff ℝ 2 (uncurry ρ))
    (hi : ∀ t, 0 ≤ t → ∀ i, Integrable (SpatialCalculus.partialD i (ρ t)))
    (hii : ∀ t, 0 ≤ t → ∀ i,
      Integrable (SpatialCalculus.partialD i (SpatialCalculus.partialD i (ρ t))))
    (hg : ∀ t, 0 ≤ t → Integrable (g t))
    (ha : ∀ t, 0 ≤ t → ∀ i, ContDiff ℝ 1 (fun X => a t X i))
    (hac : ∀ t, 0 ≤ t → ∀ i, HasCompactSupport (fun X => a t X i))
    (hdiv : ∀ t, 0 ≤ t → ∀ X, divergence a t X = 0)
    (heq : ∀ t, 0 ≤ t → ∀ X,
      deriv (fun s => ρ s X) t + advection a ρ t X = ν * laplacian ρ t X + g t X)
    (hrep : ∀ t, (fun X => r t X) =ᵐ[volume] ρ t)
    (hdrep : ∀ t, 0 ≤ t → (fun X => dr t X) =ᵐ[volume] (fun X => deriv (fun s => ρ s X) t))
    (hr : ∀ t, 0 ≤ t → HasDerivWithinAt r (dr t) (Ici 0) t)
    (hM : ∀ t, 0 ≤ t → HasDerivWithinAt M (∫ X, g t X) (Ici 0) t)
    (hzero : (∫ X, ρ 0 X) = M 0) : ∀ t, 0 ≤ t → (∫ X, ρ t X) = M t := by
  have hrate (t : ℝ) (ht : 0 ≤ t) : (∫ X, deriv (fun s => ρ s X) t) = ∫ X, g t X := by
    have hρt : ContDiff ℝ 2 (ρ t) := hρ.comp
      (contDiff_const.prodMk contDiff_id : ContDiff ℝ 2 (fun X : Coord n => (t, X)))
    exact SpatialCalculus.scalar_mass_rate hρt (hi t ht) (hii t ht) (hg t ht)
      (ha t ht) (hac t ht) (hdiv t ht) (heq t ht)
  have hm (t : ℝ) (ht : 0 ≤ t) :
      HasDerivWithinAt (fun s => ∫ X, ρ s X) (∫ X, g t X) (Ici 0) t := by
    rw [← hrate t ht]
    exact hasDerivWithinAt_integral (dρ := fun s X => deriv (fun u => ρ u X) s) hrep (hdrep t ht) (hr t ht)
  intro t ht
  apply eq_of_has_deriv_right_eq (f' := fun s => ∫ X, g s X)
      (fun s hs => (hm s hs.1).mono (fun x hx => hs.1.trans hx))
      (fun s hs => (hM s hs.1).mono (fun x hx => hs.1.trans hx))
      (fun s hs => ((hm s hs.1).continuousWithinAt.mono Icc_subset_Ici_self))
      (fun s hs => ((hM s hs.1).continuousWithinAt.mono Icc_subset_Ici_self)) hzero t
  exact ⟨ht, le_rfl⟩

end VelocityDetection.ScalarMass
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_SmoothProfilesIntegrableImpulse
attribute [-instance] _root_.OAI.VelocityDetection.TailSpace.Jets.instCompleteSpaceSubtypeDataMemSubmoduleRealCompatibleJets _root_.OAI.VelocityDetection.TailSpace.Jets.instNormedAddCommGroupSubtypeDataMemSubmoduleRealCompatibleJets _root_.OAI.VelocityDetection.TailSpace.Jets.instNormedSpaceRealSubtypeDataMemSubmoduleCompatibleJets _root_.OAI.VelocityDetection.TailSpace.instCompleteSpaceSubtypeProdZeroAtInftyContinuousMapCoordRealAEEqFunVolumeMemAddSubgroupLpOfNatENNRealSubmoduleCompatible
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection.SmoothProfiles
open scoped BigOperators Topology ContDiff
open Set Function Filter
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ContDiff
open scoped Topology ContDiff BigOperators

theorem integrable_impulse (p : Coord 2) (t : ℝ) : Integrable (impulse p t) :=
  (integrable_spatialPulse p).const_mul (pulse t)

end VelocityDetection.SmoothProfiles
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_SmoothProfilesLocalSupportImpulse
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection.SmoothProfiles
open scoped BigOperators Topology ContDiff
open Set Function Filter
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ContDiff
open scoped Topology ContDiff BigOperators
open scoped Topology ContDiff ZeroAtInfty
open scoped Topology ContDiff ZeroAtInfty BigOperators
open scoped Topology

theorem impulseData_nonpos (p : Coord 2) (t : ℝ) (ht : t ≤ 0) (X : Coord 2) :
    (impulseData p).scalar t X = 0 :=
  congrFun (impulse_zero_of_time_nonpos p ht) X

end VelocityDetection.SmoothProfiles
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_RoutingSupport
attribute [-instance] _root_.OAI.VelocityDetection.PeriodicSpace.Jets.instNormedAddCommGroupSubtypeDataMemSubmoduleRealCompatibleJets
attribute [-simp] _root_.OAI.VelocityDetection.Effective.Recipe.eval_step _root_.OAI.VelocityDetection.Observation.horizontal_join _root_.OAI.VelocityDetection.Observation.planeMass_lift _root_.OAI.VelocityDetection.PeriodicMild.PeriodicData.jets_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.averageL_apply _root_.OAI.VelocityDetection.PeriodicSpace.Jets.average_zero_scale _root_.OAI.VelocityDetection.PeriodicSpace.Jets.differentiate_average _root_.OAI.VelocityDetection.PeriodicSpace.Jets.differentiate_translate _root_.OAI.VelocityDetection.PeriodicSpace.Jets.evaluate_apply _root_.OAI.VelocityDetection.PeriodicSpace.Jets.glue_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_smul _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_zero _root_.OAI.VelocityDetection.PeriodicSpace.Jets.norm_translate _root_.OAI.VelocityDetection.PeriodicSpace.Jets.restrict_ofPeriodicCurve _root_.OAI.VelocityDetection.PeriodicSpace.Jets.restrict_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_entry _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_zero _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofPeriodicCurve _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofSmoothPeriodic _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofValue _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_product _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_smul _root_.OAI.VelocityDetection.PeriodicSpace.Jets.wordPartial_cons _root_.OAI.VelocityDetection.PeriodicSpace.Jets.wordPartial_nil _root_.OAI.VelocityDetection.PeriodicSpace.cover_add _root_.OAI.VelocityDetection.PeriodicSpace.cover_sub _root_.OAI.VelocityDetection.PeriodicSpace.cover_zero _root_.OAI.VelocityDetection.PeriodicSpace.mul_apply _root_.OAI.VelocityDetection.PeriodicSpace.norm_realLift _root_.OAI.VelocityDetection.PeriodicSpace.norm_translate _root_.OAI.VelocityDetection.PeriodicSpace.realLift_add _root_.OAI.VelocityDetection.PeriodicSpace.realLift_apply _root_.OAI.VelocityDetection.PeriodicSpace.realLift_neg _root_.OAI.VelocityDetection.PeriodicSpace.realLift_ofPeriodic _root_.OAI.VelocityDetection.PeriodicSpace.realLift_smul _root_.OAI.VelocityDetection.PeriodicSpace.realLift_sub _root_.OAI.VelocityDetection.PeriodicSpace.realLift_zero _root_.OAI.VelocityDetection.PeriodicSpace.translate_add _root_.OAI.VelocityDetection.PeriodicSpace.translate_apply _root_.OAI.VelocityDetection.PeriodicSpace.translate_zero _root_.OAI.VelocityDetection.Periodization.lattice_add _root_.OAI.VelocityDetection.Periodization.lattice_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection.RoutingArray
open scoped BigOperators Topology ContDiff
open Set Function Filter
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ContDiff
open scoped Topology ContDiff BigOperators
open scoped Topology ContDiff ZeroAtInfty
open scoped Topology ContDiff ZeroAtInfty BigOperators
open scoped Topology
open scoped Topology ContDiff BigOperators ZeroAtInfty
open Expanding UniformDerivatives JointCalculus SmoothProfiles TailSpace
variable (A : RoutingData) (ν : ℝ)

theorem force_finiteCylinderSupport (hν : 0 < ν) (p : Coord 2) (T : ℝ) :
    ∃ K : Set (Coord 2), IsCompact K ∧ ∀ t, 0 ≤ t → t ≤ T →
      ∀ X : Coord 3, horizontal X ∉ K → force A ν p t X = 0 := by
  obtain ⟨Q, hQ⟩ := exists_nat_gt T
  let a : ℝ × Coord 2 → Coord 2 :=
    fun q => ∑ n ∈ Finset.range Q, stage A ν n q.1 q.2
  have ha : HasCompactSupport a := by
    simpa only [Finset.sum_fn, a] using HasCompactSupport.finset_sum
      (fun n (_ : n ∈ Finset.range Q) => compactSupport_stage A ν hν n)
  let K : Set (Coord 2) := (Prod.snd '' tsupport (residual ν a)) ∪ tsupport (spatialPulse p)
  refine ⟨K, ((compactSupport_residual ν ha).image continuous_snd).union
    (compactSupport_spatialPulse p), ?_⟩
  intro t ht0 ht X hX
  have hev : uncurry (field A ν) =ᶠ[𝓝 (t, horizontal X)] a := by
    filter_upwards [(isOpen_lt continuous_fst continuous_const).mem_nhds (ht.trans_lt hQ)] with q hq
    exact field_eq_finite A ν hν hq q.2
  have hr : residual ν a (t, horizontal X) = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro h
    exact hX (Or.inl ⟨(t, horizontal X), h, rfl⟩)
  have hg : spatialPulse p (horizontal X) = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro h
    exact hX (Or.inr h)
  simp only [force, lift, projection_apply,
    (eventuallyEq_residual ν hev).eq_of_nhds, hr, Pi.zero_apply, uncurry_apply_pair, impulse, hg,
    mul_zero]
  ext i
  fin_cases i <;> rfl

theorem force_NavierStokes (hν : 0 < ν) (p : Coord 2) (ρ : ScalarField 2)
    (hρ : ∀ t, 0 ≤ t → ∀ X, timeD ρ t X + advection (field A ν) ρ t X =
      ν * laplacian ρ t X + impulse p t X) (hρ0 : ∀ X, ρ 0 X = 0) :
    NavierStokes ν (liftVelocity (field A ν) ρ) 0
      (force A ν p) := by
  have hn := triangular_reduction ν (field A ν) ρ (impulse p)
    (fun t _ => divergence_field A ν hν t) hρ
    (field_at_rest A ν hν (by norm_num)) hρ0
  refine ⟨?_, hn.2⟩
  intro t ht X i
  rw [force_eq_triangular A ν hν p ht]
  exact hn.1 t ht X i

theorem field_C1Tails (hν : 0 < ν) (i : Fin 2) :
    C1Tails (fun t X => field A ν t X i) :=
  c1Tails_of_smooth_support ((contDiff_apply ℝ ℝ i).comp (contDiff_field A ν hν))
    (localSupport_field A ν hν i)

theorem field_D_Tails (hν : 0 < ν) (i k : Fin 2) :
    ContinuousTails (spatialD k (fun t X => field A ν t X i)) :=
  (spatial_c1Tails_of_smooth_support (f := fun t X => field A ν t X i)
    ((contDiff_apply ℝ ℝ i).comp (contDiff_field A ν hν))
    (localSupport_field A ν hν i) k).continuous

theorem field_DD_Tails (hν : 0 < ν) (i k l : Fin 2) :
    ContinuousTails (spatialD l (spatialD k (fun t X => field A ν t X i))) :=
  second_continuousTails_of_smooth_support (f := fun t X => field A ν t X i)
    ((contDiff_apply ℝ ℝ i).comp (contDiff_field A ν hν))
    (localSupport_field A ν hν i) k l

theorem comparisonClass_of_scalar_tails (hν : 0 < ν) {ρ : ScalarField 2}
    (hρ : ContDiff ℝ ∞ (uncurry ρ)) (hr : C1Tails ρ)
    (hD : ∀ i, ContinuousTails (spatialD i ρ))
    (hDD : ∀ i k, ContinuousTails (spatialD k (spatialD i ρ))) :
    Cylinder.ComparisonClass
      (fun t x => liftVelocity (field A ν) ρ t (Cylinder.join x))
      (fun _ _ => 0) := by
  let v : ℝ → Coord 2 → Cylinder.Vect := fun t X =>
    ![field A ν t X 0, field A ν t X 1, ρ t X]
  have heq : (fun t x => liftVelocity (field A ν) ρ t (Cylinder.join x)) =
      (fun (t : ℝ) (x : Cylinder.Space) => v t x.1) := by
    funext t x
    have hh : horizontal (Cylinder.join x) = x.1 :=
      congrArg Prod.fst (Cylinder.split_join x)
    simp only [liftVelocity, hh, v]
  rw [heq]
  apply Cylinder.comparisonClass_lift_of_tails v
  · intro i
    fin_cases i
    · exact (contDiff_apply ℝ ℝ (0 : Fin 2)).comp (contDiff_field A ν hν)
    · exact (contDiff_apply ℝ ℝ (1 : Fin 2)).comp (contDiff_field A ν hν)
    · exact hρ
  · intro i
    fin_cases i
    · exact field_C1Tails A ν hν 0
    · exact field_C1Tails A ν hν 1
    · exact hr
  · intro i k
    fin_cases i
    · exact field_D_Tails A ν hν 0 k
    · exact field_D_Tails A ν hν 1 k
    · exact hD k
  · intro i k l
    fin_cases i
    · exact field_DD_Tails A ν hν 0 k l
    · exact field_DD_Tails A ν hν 1 k l
    · exact hDD k l

theorem field_slice_component (hν : 0 < ν) (t : ℝ) (i : Fin 2) :
    ContDiff ℝ 1 (fun X => field A ν t X i) :=
  ((contDiff_apply ℝ ℝ i).comp
    (SpatialCalculus.contDiff_slice (contDiff_field A ν hν) t)).of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)

theorem compactSupport_field_component (hν : 0 < ν) {t : ℝ} (ht : 0 ≤ t) (i : Fin 2) :
    HasCompactSupport (fun X => field A ν t X i) := by
  obtain ⟨K, hK, hzero⟩ := finiteCylinderSupport A ν hν t
  apply HasCompactSupport.of_support_subset_isCompact hK
  intro X hX
  by_contra hnot
  exact hX (congrFun (hzero t ht le_rfl X hnot) i)

theorem scalar_mass (hν : 0 < ν) (p : Coord 2) {ρ : ScalarField 2}
    {r dr : ℝ → Lp ℝ 1 (volume : Measure (Coord 2))}
    (hρ : ContDiff ℝ 2 (uncurry ρ))
    (hi : ∀ t, 0 ≤ t → ∀ i, Integrable (SpatialCalculus.partialD i (ρ t)))
    (hii : ∀ t, 0 ≤ t → ∀ i,
      Integrable (SpatialCalculus.partialD i (SpatialCalculus.partialD i (ρ t))))
    (heq : ∀ t, 0 ≤ t → ∀ X,
      deriv (fun s => ρ s X) t + advection (field A ν) ρ t X =
        ν * laplacian ρ t X + impulse p t X)
    (hrep : ∀ t, (fun X => r t X) =ᵐ[volume] ρ t)
    (hdrep : ∀ t, 0 ≤ t → (fun X => dr t X) =ᵐ[volume] (fun X => deriv (fun s => ρ s X) t))
    (hr : ∀ t, 0 ≤ t → HasDerivWithinAt r (dr t) (Ici 0) t)
    (hzero : ∀ X, ρ 0 X = 0) : ∀ t, 0 ≤ t → (∫ X, ρ t X) = step t := by
  refine ScalarMass.mass_eq_primitive hρ hi hii (fun t _ => integrable_impulse p t)
    (fun t _ i => field_slice_component A ν hν t i)
    (fun t ht i => compactSupport_field_component A ν hν ht i)
    (fun t _ X => divergence_field A ν hν t X)
    heq hrep hdrep hr ?_ ?_
  · intro t _
    rw [integral_impulse]
    exact (differentiable_step t).hasDerivAt.hasDerivWithinAt
  · simp only [hzero, integral_zero]
    exact Real.smoothTransition.zero.symm

theorem scalar_properties_of_C1Tails (hν : 0 < ν) (p : Coord 2) {ρ : ScalarField 2}
    (hρ : ContDiff ℝ ∞ (uncurry ρ)) (hr : C1Tails ρ)
    (hD : ∀ i, ContinuousTails (spatialD i ρ))
    (hDD : ∀ i k, ContinuousTails (spatialD k (spatialD i ρ)))
    (heq : ∀ t ≥ 0, ∀ X, timeD ρ t X + advection (field A ν) ρ t X =
      ν * laplacian ρ t X + impulse p t X)
    (hzero : ∀ X, ρ 0 X = 0) :
    (∀ t ≥ 0, ∀ X, 0 ≤ ρ t X) ∧ (∀ t, Integrable (ρ t)) ∧
      (∀ t ≥ 0, (∫ X, ρ t X) = step t) := by
  have hd (t : ℝ) (ht : 0 ≤ t) (X : Coord 2) : timeD ρ t X = deriv (fun s => ρ s X) t :=
    JointCalculus.timeD_eq_deriv ht X (hρ.differentiable (by simp) (t, X))
  have heq' (t : ℝ) (ht : 0 ≤ t) (X : Coord 2) :
      deriv (fun s => ρ s X) t + advection (field A ν) ρ t X =
        ν * laplacian ρ t X + impulse p t X := by
    rw [← hd t ht X]
    exact heq t ht X
  obtain ⟨F, hFc, hFr⟩ := hr.continuous.C0_rep
  have hF2 : ContDiff ℝ 2 (fun q : ℝ × Coord 2 => F q.1 q.2) := by
    simpa only [hFr, Function.uncurry_def] using hρ.of_le (show (2 : ℕ∞ω) ≤ ∞ by exact WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top))
  have hp := ParabolicComparison.nonnegative_of_continuous_C0 F hν.le hFc hF2
    (by simpa only [hFr] using heq') (fun X => by simpa only [hFr, hzero] using (le_refl (0 : ℝ)))
    (fun t _ X => impulse_nonneg p X t)
  obtain ⟨G, dG, -, -, hGa, hdGa, hGd⟩ := hr.L1_rep
  have hi (t : ℝ) (_ht : 0 ≤ t) (i : Fin 2) : Integrable (SpatialCalculus.partialD i (ρ t)) :=
    (hD i).integrable t
  have hii (t : ℝ) (_ht : 0 ≤ t) (i : Fin 2) :
      Integrable (SpatialCalculus.partialD i (SpatialCalculus.partialD i (ρ t))) :=
    (hDD i i).integrable t
  refine ⟨?_, fun t => hr.continuous.integrable t, ?_⟩
  · simpa only [hFr] using hp
  · apply scalar_mass A ν hν p (hρ.of_le (by exact WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top))) hi hii heq' hGa ?_ hGd hzero
    intro t ht
    have hh := hdGa t ht
    exact hh.trans (Filter.Eventually.of_forall (hd t ht))

theorem contDiff_scalarSolution (hν : 0 < ν) (p : Coord 2) :
    ContDiff ℝ ∞ (uncurry (scalarSolution A ν hν p)) :=
  MildScalar.contDiff_scalar hν _ _ (impulseData_nonpos p)

theorem scalarSolution_C1Tails (hν : 0 < ν) (p : Coord 2) :
    C1Tails (scalarSolution A ν hν p) :=
  MildScalar.scalar_C1Tails hν _ _

theorem scalarSolution_D_Tails (hν : 0 < ν) (p : Coord 2) (i : Fin 2) :
    ContinuousTails (spatialD i (scalarSolution A ν hν p)) :=
  MildScalar.scalar_D_Tails hν _ _ i

theorem scalarSolution_DD_Tails (hν : 0 < ν) (p : Coord 2) (i j : Fin 2) :
    ContinuousTails (spatialD j (spatialD i (scalarSolution A ν hν p))) :=
  MildScalar.scalar_DD_Tails hν _ _ i j

theorem scalarSolution_equation (hν : 0 < ν) (p : Coord 2) {t : ℝ} (ht : 0 ≤ t) (X : Coord 2) :
    timeD (scalarSolution A ν hν p) t X +
      advection (field A ν) (scalarSolution A ν hν p) t X =
        ν * laplacian (scalarSolution A ν hν p) t X + impulse p t X := by
  exact MildScalar.scalar_equation hν (driftData A ν hν) (impulseData p)
    (fun t _ X => divergence_field A ν hν t X) ht X

@[simp] theorem scalarSolution_zero (hν : 0 < ν) (p X : Coord 2) :
    scalarSolution A ν hν p 0 X = 0 :=
  MildScalar.scalar_zero hν _ _ X

theorem scalarSolution_properties (hν : 0 < ν) (p : Coord 2) :
    (∀ t ≥ 0, ∀ X, 0 ≤ scalarSolution A ν hν p t X) ∧
    (∀ t, Integrable (scalarSolution A ν hν p t)) ∧
    (∀ t ≥ 0, (∫ X, scalarSolution A ν hν p t X) = step t) :=
  scalar_properties_of_C1Tails A ν hν p
    (contDiff_scalarSolution A ν hν p)
    (scalarSolution_C1Tails A ν hν p)
    (scalarSolution_D_Tails A ν hν p)
    (scalarSolution_DD_Tails A ν hν p)
    (fun _ ht => scalarSolution_equation A ν hν p ht)
    (scalarSolution_zero A ν hν p)

theorem contDiff_velocity (hν : 0 < ν) (p : Coord 2) :
    ContDiff ℝ ∞ (uncurry (velocity A ν hν p)) := by
  convert JointCalculus.contDiff_lift (contDiff_field A ν hν)
    (contDiff_scalarSolution A ν hν p) using 1
  all_goals try with_reducible_and_instances rfl
  funext q
  simp only [uncurry, velocity, liftVelocity, JointCalculus.lift, JointCalculus.projection_apply]

theorem velocity_comparisonClass (hν : 0 < ν) (p : Coord 2) :
    Cylinder.ComparisonClass
      (fun t x => velocity A ν hν p t (Cylinder.join x)) (fun _ _ => 0) :=
  comparisonClass_of_scalar_tails A ν hν
    (contDiff_scalarSolution A ν hν p)
    (scalarSolution_C1Tails A ν hν p)
    (scalarSolution_D_Tails A ν hν p)
    (scalarSolution_DD_Tails A ν hν p)

theorem velocity_NavierStokes (hν : 0 < ν) (p : Coord 2) :
    NavierStokes ν (velocity A ν hν p) (fun _ _ => 0)
      (force A ν p) :=
  force_NavierStokes A ν hν p _
    (fun _ ht => scalarSolution_equation A ν hν p ht)
    (scalarSolution_zero A ν hν p)

end VelocityDetection.RoutingArray
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_RoutingArrayTrace
attribute [-simp] _root_.OAI.VelocityDetection.Effective.ArrayRecipe.eval_duration _root_.OAI.VelocityDetection.Effective.ArrayRecipe.eval_initialCode _root_.OAI.VelocityDetection.Effective.ArrayRecipe.eval_path _root_.OAI.VelocityDetection.Effective.ArrayRecipe.eval_radius _root_.OAI.VelocityDetection.Effective.ArrayRecipe.eval_spacing _root_.OAI.VelocityDetection.Effective.ArrayRecipe.eval_start _root_.OAI.VelocityDetection.Effective.Recipe.eval_center _root_.OAI.VelocityDetection.Effective.Recipe.eval_step _root_.OAI.VelocityDetection.MachineTorus.trace_initial _root_.OAI.VelocityDetection.PeriodicMild.PeriodicData.jets_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.averageL_apply _root_.OAI.VelocityDetection.PeriodicSpace.Jets.average_zero_scale _root_.OAI.VelocityDetection.PeriodicSpace.Jets.differentiate_average _root_.OAI.VelocityDetection.PeriodicSpace.Jets.differentiate_translate _root_.OAI.VelocityDetection.PeriodicSpace.Jets.evaluate_apply _root_.OAI.VelocityDetection.PeriodicSpace.Jets.glue_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_smul _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_zero _root_.OAI.VelocityDetection.PeriodicSpace.Jets.norm_translate _root_.OAI.VelocityDetection.PeriodicSpace.Jets.restrict_ofPeriodicCurve _root_.OAI.VelocityDetection.PeriodicSpace.Jets.restrict_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_entry _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_zero _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofPeriodicCurve _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofSmoothPeriodic _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofValue _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_product _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_smul _root_.OAI.VelocityDetection.PeriodicSpace.Jets.wordPartial_cons _root_.OAI.VelocityDetection.PeriodicSpace.Jets.wordPartial_nil _root_.OAI.VelocityDetection.PeriodicSpace.cover_add _root_.OAI.VelocityDetection.PeriodicSpace.cover_sub _root_.OAI.VelocityDetection.PeriodicSpace.cover_zero _root_.OAI.VelocityDetection.PeriodicSpace.mul_apply _root_.OAI.VelocityDetection.PeriodicSpace.norm_realLift _root_.OAI.VelocityDetection.PeriodicSpace.norm_translate _root_.OAI.VelocityDetection.PeriodicSpace.realLift_add _root_.OAI.VelocityDetection.PeriodicSpace.realLift_apply _root_.OAI.VelocityDetection.PeriodicSpace.realLift_neg _root_.OAI.VelocityDetection.PeriodicSpace.realLift_ofPeriodic _root_.OAI.VelocityDetection.PeriodicSpace.realLift_smul _root_.OAI.VelocityDetection.PeriodicSpace.realLift_sub _root_.OAI.VelocityDetection.PeriodicSpace.realLift_zero _root_.OAI.VelocityDetection.PeriodicSpace.translate_add _root_.OAI.VelocityDetection.PeriodicSpace.translate_apply _root_.OAI.VelocityDetection.PeriodicSpace.translate_zero _root_.OAI.VelocityDetection.Periodization.lattice_add _root_.OAI.VelocityDetection.Periodization.lattice_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection.RoutingArray
open scoped BigOperators Topology ContDiff
open Set Function Filter
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ContDiff
open scoped Topology ContDiff BigOperators
open scoped Topology ContDiff ZeroAtInfty
open scoped Topology ContDiff ZeroAtInfty BigOperators
open scoped Topology
open scoped Topology ContDiff BigOperators ZeroAtInfty
open Expanding MovingCutoff SmoothProfiles SpatialCalculus
variable (A : RoutingData) (ν : ℝ) (tr : Trace A)

theorem runPath_start (n : ℕ) :
    runPath A ν tr n (startTime ν A.K A.D n) = point A ν tr n :=
  CenterPaths.signed_start _ _ _ _ _ _ _ _

theorem runPath_end (hν : 0 < ν) (n : ℕ) :
    runPath A ν tr n (startTime ν A.K A.D (n + 1)) = point A ν tr (n + 1) :=
  CenterPaths.signed_end
    (lt_of_lt_of_le zero_lt_one (duration_ge_one hν A.K_nonneg A.D_ge_one n)) _ _ _ _ _ _ _

theorem runPath_joins (hν : 0 < ν) (n : ℕ) :
    runPath A ν tr n (startTime ν A.K A.D (n + 1)) =
      runPath A ν tr (n + 1) (startTime ν A.K A.D (n + 1)) := by
  rw [runPath_end A ν tr hν, runPath_start]

theorem runPath_eq_installed (n : ℕ) (h : tr.stopped n = false) :
    runPath A ν tr n = path A ν n (tr.instruction n h) := by
  unfold runPath
  have hs : tr.sign n = -1 := by simp [Trace.sign, h]
  rw [hs, CenterPaths.signed_source_negative]
  simp only [path, tr.source_eq n h, tr.target_eq n h, tr.sign_eq n h, Trace.sign]

theorem runPath_plateau (hν : 0 < ν) (n : ℕ) (h : tr.stopped n = false) {t : ℝ}
    (ht : t ∈ Icc (startTime ν A.K A.D n) (startTime ν A.K A.D (n + 1)))
    (X : Coord 2) (hX : ∀ i, |X i - runPath A ν tr n t i| ≤ radius ν A.K A.D n) :
    field A ν t X = deriv (runPath A ν tr n) t := by
  rw [runPath_eq_installed A ν tr n h] at hX ⊢
  exact field_plateau A ν hν n (tr.instruction n h) ht X hX

theorem runPath_negative (hν : 0 < ν) (n : ℕ) (h : tr.stopped n = false)
    (hn : tr.stopped (n + 1) = false) (t : ℝ) :
    runPath A ν tr n t 1 ≤ -spacing ν A.K A.D n := by
  rw [runPath_eq_installed A ν tr n h]
  apply path_negative A ν hν
  simp only [tr.sign_eq n h, hn, Bool.false_eq_true, ↓reduceIte]

theorem loss_lt (hν : 0 < ν) : loss A ν < (1 / 24 : ℝ) :=
  total_loss_lt hν A.K_nonneg A.D_ge_one

theorem loading_loss_le_loss (hν : 0 < ν) :
    ν * 3000 / radius ν A.K A.D 0 ^ 2 ≤ loss A ν := by
  have heq : ν * 3000 / radius ν A.K A.D 0 ^ 2 =
      ν * 3000 * (initialRadius ν A.K A.D)⁻¹ ^ 2 := by
    simp only [radius, pow_zero, mul_one, inv_pow, div_eq_mul_inv]
  rw [heq, loss, mul_add]
  have hs : 0 ≤ ∑' n : ℕ, duration ν A.K A.D n /
      radius ν A.K A.D n ^ 2 :=
    tsum_nonneg (fun n => (loss_term_bound hν A.K_nonneg A.D_ge_one n).1)
  have : 0 ≤ ν * 3000 * (∑' n : ℕ, duration ν A.K A.D n /
      radius ν A.K A.D n ^ 2) := by positivity
  linarith

end VelocityDetection.RoutingArray
end

noncomputable section
namespace VelocityDetection.RoutingArray
open scoped BigOperators Topology ContDiff
open Set Function Filter
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ContDiff
open scoped Topology ContDiff BigOperators
open scoped Topology ContDiff ZeroAtInfty
open scoped Topology ContDiff ZeroAtInfty BigOperators
open scoped Topology
open scoped Topology ContDiff BigOperators ZeroAtInfty
open Expanding MovingCutoff SmoothProfiles SpatialCalculus
variable (A : RoutingData) (ν : ℝ) (tr : Trace A)
variable (hν : 0 < ν) {ρ : ScalarField 2}
    (hρ : ContDiff ℝ 2 (uncurry ρ))
    (heq : ∀ t, 0 ≤ t → ∀ X,
      deriv (fun s => ρ s X) t + advection (field A ν) ρ t X =
        ν * laplacian ρ t X + impulse (point A ν tr 0) t X)
    (hρinit : ∀ X, ρ 0 X = 0)
    (hρint : ∀ t, 0 ≤ t → Integrable (ρ t))
    (hρnonneg : ∀ t, 0 ≤ t → ∀ X, 0 ≤ ρ t X)
    (hmass : ∀ t, 0 ≤ t → (∫ X, ρ t X) = step t)

include hν hρ heq hρinit hρint hρnonneg hmass

theorem retained_loading {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (∫ X, ρ t X) - capture (radius ν A.K A.D 0)
        (fun _ => point A ν tr 0) ρ t ≤
      ν * 3000 / radius ν A.K A.D 0 ^ 2 := by
  have hR : 0 < radius ν A.K A.D 0 :=
    lt_of_lt_of_le zero_lt_one (radius_ge_one hν A.K_nonneg A.D_ge_one 0)
  have hu (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) t) : 0 ≤ s := hs.1.le
  have h := retention_on_interval (ν := ν)
    (R := radius ν A.K A.D 0)
    (a := field A ν) (g := impulse (point A ν tr 0))
    (c := fun _ => point A ν tr 0) (M := step)
    hR hν.le ht.1 hρ contDiff_const Real.smoothTransition.continuous.continuousOn
    (fun s _ => by rw [integral_impulse]; exact (differentiable_step s).hasDerivAt)
    (fun s _ => field_slice_component A ν hν s)
    (fun s _ => (contDiff_impulse (point A ν tr 0)).continuous.comp
      (continuous_const.prodMk continuous_id))
    (fun s _ X => divergence_field A ν hν s X)
    (fun s hs X => heq s (hu s hs) X)
    (fun s hs X _ => by
      rw [field_at_rest A ν hν (hs.2.le.trans ht.2) X]
      symm
      exact deriv_const s _)
    (fun s hs => hρint s (hu s hs)) (fun s hs => hρnonneg s (hu s hs))
    (fun s hs => by rw [hmass s (hu s hs)]; exact Real.smoothTransition.le_one s)
    (fun s _ X hX i => by
      have hsupport := (impulse_support_bound (point A ν tr 0) X s hX).2.2 i
      have hlarge := radius_ge_one hν A.K_nonneg A.D_ge_one 0
      linarith)
  have hz : capture (radius ν A.K A.D 0)
      (fun _ => point A ν tr 0) ρ 0 = 0 := by
    simp only [capture, hρinit, mul_zero, integral_zero]
  rw [hz, show step 0 = 0 from Real.smoothTransition.zero_of_nonpos le_rfl, zero_sub,
    sub_zero, ← hmass t ht.1] at h
  have hm := mul_le_mul_of_nonneg_left ht.2 (by positivity :
    0 ≤ ν * 3000 / radius ν A.K A.D 0 ^ 2)
  exact h.trans (by simpa using hm)

theorem retained_at_loading_end :
    step (startTime ν A.K A.D 0) -
      capture (radius ν A.K A.D 0) (runPath A ν tr 0) ρ
        (startTime ν A.K A.D 0) ≤
      ν * 3000 / radius ν A.K A.D 0 ^ 2 := by
  have hc : capture (radius ν A.K A.D 0)
      (runPath A ν tr 0) ρ (startTime ν A.K A.D 0) =
      capture (radius ν A.K A.D 0)
      (fun _ => point A ν tr 0) ρ 1 := by
    unfold capture
    rw [runPath_start]
    rfl
  rw [hc]
  change step 1 - _ ≤ _
  rw [← hmass 1 (by norm_num)]
  exact retained_loading A ν tr hν hρ heq hρinit hρint hρnonneg hmass ⟨by norm_num, le_rfl⟩

theorem retained_stages {n : ℕ}
    (hactive : ∀ k ≤ n, tr.stopped k = false)
    {t : ℝ} (ht : t ∈ Icc (startTime ν A.K A.D n)
      (startTime ν A.K A.D (n + 1))) :
    (∫ X, ρ t X) - capture (radius ν A.K A.D n)
      (runPath A ν tr n) ρ t ≤ loss A ν := by
  have hR (k : ℕ) : 0 < radius ν A.K A.D k :=
    lt_of_lt_of_le zero_lt_one (radius_ge_one hν A.K_nonneg A.D_ge_one k)
  have hτ (k : ℕ) : startTime ν A.K A.D k ≤ startTime ν A.K A.D (k + 1) :=
    (startTime_strictMono hν A.K_nonneg A.D_ge_one).monotone (Nat.le_succ k)
  have hu (k : ℕ) (s : ℝ) (hs : s ∈ Icc (startTime ν A.K A.D k)
      (startTime ν A.K A.D (k + 1))) : 1 ≤ s := by
    linarith [startTime_ge hν A.K_nonneg A.D_ge_one k,
      Nat.cast_nonneg (α := ℝ) k, hs.1]
  have loss_eq (k : ℕ) :
      (ν * 3000 / radius ν A.K A.D k ^ 2) *
        (startTime ν A.K A.D (k + 1) - startTime ν A.K A.D k) =
      ν * 3000 * (duration ν A.K A.D k / radius ν A.K A.D k ^ 2) := by
    rw [startTime, add_sub_cancel_left]
    ring
  have hsummable : Summable (fun k => (ν * 3000 / radius ν A.K A.D k ^ 2) *
      (startTime ν A.K A.D (k + 1) - startTime ν A.K A.D k)) := by
    simp_rw [loss_eq]
    exact (summable_loss hν A.K_nonneg A.D_ge_one).mul_left _
  have h := retention_le_series (ν := ν)
    (R := radius ν A.K A.D) (τ := startTime ν A.K A.D)
    (a := field A ν) (g := impulse (point A ν tr 0))
    (c := runPath A ν tr) (M := step)
    hν.le hR hτ (radius_next_ge hν A.K_nonneg A.D_ge_one) hρ
    (fun k => (contDiff_runPath A ν tr k).of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top))
    (runPath_joins A ν tr hν)
    (fun _ => Real.smoothTransition.continuous.continuousOn)
    (fun _ s _ => by rw [integral_impulse]; exact (differentiable_step s).hasDerivAt)
    (fun _ s _ => field_slice_component A ν hν s)
    (fun _ s _ => (contDiff_impulse (point A ν tr 0)).continuous.comp
      (continuous_const.prodMk continuous_id))
    (fun _ s _ X => divergence_field A ν hν s X)
    (fun k s hs X => heq s (by linarith [hu k s ⟨hs.1.le, hs.2.le⟩]) X)
    (fun k hk s hs X hX => runPath_plateau A ν tr hν
      k (hactive k hk) ⟨hs.1.le, hs.2.le⟩ X hX)
    (fun k s hs => hρint s (by linarith [hu k s hs]))
    (fun k s hs => hρnonneg s (by linarith [hu k s hs]))
    (fun k s hs => by
      rw [hmass s (by linarith [hu k s ⟨hs.1.le, hs.2.le⟩])]
      exact Real.smoothTransition.le_one s)
    (fun k s hs X hX _ => by
      have hz := impulse_zero_of_time_one_le (point A ν tr 0)
        (hu k s ⟨hs.1.le, hs.2.le⟩)
      exact False.elim (hX (congrFun hz X))) hsummable ht
  have hload := retained_at_loading_end A ν tr hν hρ heq hρinit hρint hρnonneg hmass
  rw [← hmass t (by linarith [hu n t ht])] at h
  simp_rw [loss_eq] at h
  rw [tsum_mul_left] at h
  have hbudget : loss A ν = ν * 3000 / radius ν A.K A.D 0 ^ 2 +
      ν * 3000 * (∑' k : ℕ, duration ν A.K A.D k / radius ν A.K A.D k ^ 2) := by
    simp only [loss, mul_add, radius, pow_zero, mul_one, inv_pow, div_eq_mul_inv]
  rw [hbudget]
  linarith

theorem nonterminal_mass_small (hnever : ¬ tr.Stops)
    {t : ℝ} (ht : 0 ≤ t) :
    (∫ X in Observation.upperHalfPlane, ρ t X) < (1 / 4 : ℝ) := by
  have hn (k : ℕ) : tr.stopped k = false := by
    cases h : tr.stopped k
    · rfl
    · exact False.elim (hnever ⟨k, h⟩)
  have hactive (k : ℕ) : tr.stopped k = false := hn k
  have hR (k : ℕ) : 0 < radius ν A.K A.D k :=
    lt_of_lt_of_le zero_lt_one (radius_ge_one hν A.K_nonneg A.D_ge_one k)
  by_cases ht₁ : t ≤ 1
  · apply Cutoff.upper_mass_small (hR 0) (hρint t ht) (hρnonneg t ht)
      (c := point A ν tr 0)
      (δ := loss A ν)
    · have hc : point A ν tr 0 1 = -spacing ν A.K A.D 0 := by
        simp only [point, Trace.sign, hn 0, Bool.false_eq_true, ↓reduceIte, neg_one_mul, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [hc, spacing]
      linarith [hR 0]
    · exact loss_lt A ν hν
    · exact (retained_loading A ν tr hν hρ heq hρinit hρint hρnonneg hmass
        ⟨ht, ht₁⟩).trans (loading_loss_le_loss A ν hν)
  · obtain ⟨n, hstage⟩ := ExpandingArray.time_in_stage hν A.K_nonneg A.D_ge_one (le_of_not_ge ht₁)
    apply Cutoff.upper_mass_small (hR n) (hρint t ht) (hρnonneg t ht)
      (c := runPath A ν tr n t)
      (δ := loss A ν)
    · have hneg := runPath_negative A ν tr hν n
        (hactive n) (hn (n + 1)) t
      rw [spacing] at hneg
      linarith [hR n]
    · exact loss_lt A ν hν
    · exact retained_stages A ν tr hν hρ heq hρinit hρint hρnonneg hmass
        (fun k _ => hactive k) hstage

theorem terminal_mass_large (hinit : tr.stopped 0 = false)
    (hreach : tr.Stops) :
    ∃ t : ℝ, 0 ≤ t ∧ (3 / 4 : ℝ) < ∫ X in Observation.upperHalfPlane, ρ t X := by
  let hex : ∃ n, tr.stopped n = true := hreach
  have hzero : Nat.find hex ≠ 0 := by
    intro hz
    have h := Nat.find_spec hex
    rw [hz, hinit] at h
    cases h
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hzero
  have hfirst : tr.stopped (n + 1) = true := by
    simpa only [hn] using Nat.find_spec hex
  have hactive (k : ℕ) (hk : k ≤ n) : tr.stopped k = false :=
    Bool.eq_false_iff.mpr (Nat.find_min hex (by omega))
  let t := startTime ν A.K A.D (n + 1)
  have ht₁ : 1 ≤ t := by
    have h := startTime_ge hν A.K_nonneg A.D_ge_one (n + 1)
    dsimp [t]
    linarith [Nat.cast_nonneg (α := ℝ) (n + 1)]
  have ht : 0 ≤ t := by linarith
  have hR : 0 < radius ν A.K A.D n :=
    lt_of_lt_of_le zero_lt_one (radius_ge_one hν A.K_nonneg A.D_ge_one n)
  refine ⟨t, ht, ?_⟩
  apply Cutoff.upper_mass_large hR (hρint t ht) (hρnonneg t ht)
      (c := runPath A ν tr n t)
      (δ := loss A ν)
  · dsimp [t]
    rw [runPath_end A ν tr hν]
    have hc : point A ν tr (n + 1) 1 =
        spacing ν A.K A.D (n + 1) := by
      simp only [point, Trace.sign, hfirst, ↓reduceIte, one_mul, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [hc, spacing]
    linarith [radius_next_ge hν A.K_nonneg A.D_ge_one n]
  · exact loss_lt A ν hν
  · rw [hmass t ht]
    exact Real.smoothTransition.one_of_one_le ht₁
  · apply retained_stages A ν tr hν hρ heq hρinit hρint hρnonneg hmass
      hactive
    exact ⟨(startTime_strictMono hν A.K_nonneg A.D_ge_one).monotone (Nat.le_succ n), le_rfl⟩

theorem scalar_detection (hinit : tr.stopped 0 = false) :
    Observation.planeEvent (liftVelocity (field A ν) ρ) ↔
      tr.Stops := by
  rw [Observation.planeEvent_lift]
  constructor
  · rintro ⟨t, ht, hmarg⟩
    by_contra hnever
    have h := nonterminal_mass_small A ν tr hν hρ heq hρinit hρint hρnonneg hmass
      hnever ht
    linarith
  · intro hreach
    obtain ⟨t, ht, hmarg⟩ := terminal_mass_large A ν tr hν hρ heq hρinit hρint hρnonneg hmass
      hinit hreach
    exact ⟨t, ht, lt_trans (by norm_num) hmarg⟩

end VelocityDetection.RoutingArray
end

noncomputable section
namespace VelocityDetection.RoutingArray
open scoped BigOperators Topology ContDiff
open Set Function Filter
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ContDiff
open scoped Topology ContDiff BigOperators
open scoped Topology ContDiff ZeroAtInfty
open scoped Topology ContDiff ZeroAtInfty BigOperators
open scoped Topology
open scoped Topology ContDiff BigOperators ZeroAtInfty
open Expanding MovingCutoff SmoothProfiles SpatialCalculus
variable (A : RoutingData) (ν : ℝ) (tr : Trace A)

theorem velocity_detection (hν : 0 < ν) (hinit : tr.stopped 0 = false) :
    Observation.planeEvent (velocity A ν hν (point A ν tr 0)) ↔ tr.Stops := by
  let p := point A ν tr 0
  have hρ := contDiff_scalarSolution A ν hν p
  obtain ⟨hpos, hint, hmass⟩ := scalarSolution_properties A ν hν p
  exact scalar_detection A ν tr hν (hρ.of_le (WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top)))
    (fun t ht X => by
      rw [← JointCalculus.timeD_eq_deriv ht X (hρ.differentiable (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top) (t, X))]
      exact scalarSolution_equation A ν hν p ht X)
    (scalarSolution_zero A ν hν p) (fun t _ => hint t) hpos hmass hinit

end VelocityDetection.RoutingArray
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_HistoryRoutingTrace
attribute [-simp] _root_.OAI.VelocityDetection.Effective.ArrayRecipe.eval_duration _root_.OAI.VelocityDetection.Effective.ArrayRecipe.eval_initialCode _root_.OAI.VelocityDetection.Effective.ArrayRecipe.eval_path _root_.OAI.VelocityDetection.Effective.ArrayRecipe.eval_radius _root_.OAI.VelocityDetection.Effective.ArrayRecipe.eval_sign _root_.OAI.VelocityDetection.Effective.ArrayRecipe.eval_spacing _root_.OAI.VelocityDetection.Effective.ArrayRecipe.eval_start _root_.OAI.VelocityDetection.Effective.ChartRecipe.cast_radius _root_.OAI.VelocityDetection.Effective.ChartRecipe.cast_scale _root_.OAI.VelocityDetection.Effective.ChartRecipe.cast_targetHeight _root_.OAI.VelocityDetection.Effective.ChartRecipe.eval_clock _root_.OAI.VelocityDetection.Effective.ChartRecipe.eval_duration _root_.OAI.VelocityDetection.Effective.ChartRecipe.eval_initial _root_.OAI.VelocityDetection.Effective.ChartRecipe.eval_localTime _root_.OAI.VelocityDetection.Effective.ChartRecipe.eval_path _root_.OAI.VelocityDetection.Effective.ChartRecipe.eval_weight _root_.OAI.VelocityDetection.MachineTorus.trace_initial _root_.OAI.VelocityDetection.PeriodicMild.PeriodicData.jets_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.averageL_apply _root_.OAI.VelocityDetection.PeriodicSpace.Jets.average_zero_scale _root_.OAI.VelocityDetection.PeriodicSpace.Jets.differentiate_average _root_.OAI.VelocityDetection.PeriodicSpace.Jets.differentiate_translate _root_.OAI.VelocityDetection.PeriodicSpace.Jets.evaluate_apply _root_.OAI.VelocityDetection.PeriodicSpace.Jets.glue_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_smul _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_zero _root_.OAI.VelocityDetection.PeriodicSpace.Jets.norm_translate _root_.OAI.VelocityDetection.PeriodicSpace.Jets.restrict_ofPeriodicCurve _root_.OAI.VelocityDetection.PeriodicSpace.Jets.restrict_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_entry _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_zero _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofPeriodicCurve _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofSmoothPeriodic _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofValue _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_product _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_smul _root_.OAI.VelocityDetection.PeriodicSpace.Jets.wordPartial_cons _root_.OAI.VelocityDetection.PeriodicSpace.Jets.wordPartial_nil _root_.OAI.VelocityDetection.PeriodicSpace.cover_add _root_.OAI.VelocityDetection.PeriodicSpace.cover_sub _root_.OAI.VelocityDetection.PeriodicSpace.cover_zero _root_.OAI.VelocityDetection.PeriodicSpace.mul_apply _root_.OAI.VelocityDetection.PeriodicSpace.norm_realLift _root_.OAI.VelocityDetection.PeriodicSpace.norm_translate _root_.OAI.VelocityDetection.PeriodicSpace.realLift_add _root_.OAI.VelocityDetection.PeriodicSpace.realLift_apply _root_.OAI.VelocityDetection.PeriodicSpace.realLift_neg _root_.OAI.VelocityDetection.PeriodicSpace.realLift_ofPeriodic _root_.OAI.VelocityDetection.PeriodicSpace.realLift_smul _root_.OAI.VelocityDetection.PeriodicSpace.realLift_sub _root_.OAI.VelocityDetection.PeriodicSpace.realLift_zero _root_.OAI.VelocityDetection.PeriodicSpace.translate_add _root_.OAI.VelocityDetection.PeriodicSpace.translate_apply _root_.OAI.VelocityDetection.PeriodicSpace.translate_zero _root_.OAI.VelocityDetection.Periodization.lattice_add _root_.OAI.VelocityDetection.Periodization.lattice_zero _root_.OAI.VelocityDetection.Prelude.applyRule_embed _root_.OAI.VelocityDetection.Prelude.table_cast _root_.OAI.VelocityDetection.Prelude.table_last
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection.HistoryRouting
open scoped BigOperators Topology ContDiff
open Set Function Filter
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ContDiff
open scoped Topology ContDiff BigOperators
open scoped Topology ContDiff ZeroAtInfty
open scoped Topology ContDiff ZeroAtInfty BigOperators
open scoped Topology
open scoped Topology ContDiff BigOperators ZeroAtInfty
open Set Function
open Stacks
variable {N b : ℕ} (hN : 0 < N) (hb : 0 < b)
  (table : Fin N → Fin b → Option (Rule (Fin N) b))
  (m : ℕ) (c₀ : Stacks.Configuration (Fin N))
  (hc₀ : c₀.leftStack < capacity b (m + 1) 0 ∧ c₀.rightStack < capacity b (m + 1) 0)

theorem trace_stops_iff : (trace hN hb table m c₀ hc₀).Stops ↔ History.Halts hb table c₀ := by
  simp only [RoutingArray.Trace.Stops, trace, Option.isNone_iff_eq_none, History.orbit_tape,
    History.Halts]

include hc₀ in

theorem trace_initialPoint (ν : ℝ) (hactive : (lookup hb table c₀).isSome) :
    RoutingArray.point (data hN hb table m) ν (trace hN hb table m c₀ hc₀) 0 =
      initialPoint (N := N) (b := b) m c₀ ν := by
  have h : (lookup hb table c₀).isNone = false := by simpa using hactive
  simp [RoutingArray.point, RoutingArray.Trace.sign, trace, History.orbit_zero,
    initialPoint, h, data]

include hc₀ in

theorem velocity_detection (ν : ℝ) (hν : 0 < ν) (hactive : (lookup hb table c₀).isSome) :
    Observation.planeEvent (RoutingArray.velocity (data hN hb table m) ν hν
      (initialPoint (N := N) (b := b) m c₀ ν)) ↔ History.Halts hb table c₀ := by
  rw [← trace_initialPoint hN hb table m c₀ hc₀ ν hactive]
  apply (RoutingArray.velocity_detection (data hN hb table m) ν
    (trace hN hb table m c₀ hc₀) hν ?_).trans (trace_stops_iff hN hb table m c₀ hc₀)
  change (lookup hb table c₀).isNone = false
  simpa using hactive

end VelocityDetection.HistoryRouting
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_Prelude
attribute [-simp] _root_.OAI.VelocityDetection.Effective.ArrayRecipe.eval_path _root_.OAI.VelocityDetection.Effective.ArrayRecipe.eval_sign _root_.OAI.VelocityDetection.Effective.ChartRecipe.cast_radius _root_.OAI.VelocityDetection.Effective.ChartRecipe.cast_scale _root_.OAI.VelocityDetection.Effective.ChartRecipe.cast_targetHeight _root_.OAI.VelocityDetection.Effective.ChartRecipe.eval_clock _root_.OAI.VelocityDetection.Effective.ChartRecipe.eval_duration _root_.OAI.VelocityDetection.Effective.ChartRecipe.eval_initial _root_.OAI.VelocityDetection.Effective.ChartRecipe.eval_localTime _root_.OAI.VelocityDetection.Effective.ChartRecipe.eval_path _root_.OAI.VelocityDetection.Effective.ChartRecipe.eval_weight _root_.OAI.VelocityDetection.History.config_activeOf _root_.OAI.VelocityDetection.HistoryRouting.abs_sign _root_.OAI.VelocityDetection.TapeCodes.config_init _root_.OAI.VelocityDetection.TapeCodes.tape_read
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection.Prelude
open scoped BigOperators Topology ContDiff
open Set Function Filter
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ContDiff
open scoped Topology ContDiff BigOperators
open scoped Topology ContDiff ZeroAtInfty
open scoped Topology ContDiff ZeroAtInfty BigOperators
open scoped Topology
open Stacks
variable {N b : ℕ} (hb : 0 < b)
  (table : Fin N → Fin b → Option (Rule (Fin N) b)) (q₀ : Fin N)

theorem lookup_embed (c : Configuration (Fin N)) :
    lookup hb (table' table q₀) (embed c) = (lookup hb table c).map rule := by
  simp [lookup, embed]

theorem lookup_initial (x y : ℕ) :
    (lookup hb (table' table q₀) (initial (N := N) x y)).isSome := by
  simp only [lookup, initial, table_last, Option.isSome_some]

theorem next_initial (x y : ℕ) :
    next hb (table' table q₀) (initial (N := N) x y) = embed ⟨q₀, x, y⟩ := by
  have hm : y % b ≤ y := Nat.mod_le y b
  simp only [next, lookup, initial, table_last, Option.elim_some, applyRule, Stacks.update, embed]
  congr 1
  omega

theorem next_embed (c : Configuration (Fin N)) :
    next hb (table' table q₀) (embed c) = embed (next hb table c) := by
  simp only [next, lookup_embed]
  cases h : lookup hb table c <;> rfl

theorem orbit_initial (x y n : ℕ) :
    orbit hb (table' table q₀) (initial (N := N) x y) (n + 1) =
      embed (orbit hb table ⟨q₀, x, y⟩ n) := by
  induction n with
  | zero => exact next_initial hb table q₀ x y
  | succ n ih => rw [orbit_succ, ih, next_embed, orbit_succ]

theorem halts_initial (x y : ℕ) :
    History.Halts hb (table' table q₀) (initial (N := N) x y) ↔
      History.Halts hb table ⟨q₀, x, y⟩ := by
  constructor
  · rintro ⟨n, hn⟩
    cases n with
    | zero =>
      have hi := lookup_initial hb table q₀ x y
      simp only [orbit_zero] at hn
      simp only [hn, Option.isSome_none, Bool.false_eq_true] at hi
    | succ n =>
      rw [orbit_initial, lookup_embed, Option.map_eq_none_iff] at hn
      exact ⟨n, hn⟩
  · rintro ⟨n, hn⟩
    refine ⟨n + 1, ?_⟩
    rw [orbit_initial, lookup_embed, hn, Option.map_none]

end VelocityDetection.Prelude
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_StacksOptionStep
attribute [-simp] _root_.OAI.VelocityDetection.Effective.ArrayRecipe.eval_path _root_.OAI.VelocityDetection.Effective.ArrayRecipe.eval_sign _root_.OAI.VelocityDetection.Effective.ChartRecipe.cast_radius _root_.OAI.VelocityDetection.Effective.ChartRecipe.cast_scale _root_.OAI.VelocityDetection.Effective.ChartRecipe.cast_targetHeight _root_.OAI.VelocityDetection.Effective.ChartRecipe.eval_clock _root_.OAI.VelocityDetection.Effective.ChartRecipe.eval_duration _root_.OAI.VelocityDetection.Effective.ChartRecipe.eval_initial _root_.OAI.VelocityDetection.Effective.ChartRecipe.eval_localTime _root_.OAI.VelocityDetection.Effective.ChartRecipe.eval_path _root_.OAI.VelocityDetection.Effective.ChartRecipe.eval_weight _root_.OAI.VelocityDetection.History.config_activeOf _root_.OAI.VelocityDetection.HistoryRouting.abs_sign _root_.OAI.VelocityDetection.Prelude.applyRule_embed _root_.OAI.VelocityDetection.Prelude.table_cast _root_.OAI.VelocityDetection.Prelude.table_last _root_.OAI.VelocityDetection.TapeCodes.config_init _root_.OAI.VelocityDetection.TapeCodes.tape_read
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection.Stacks
open scoped BigOperators Topology ContDiff
open Set Function Filter
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ContDiff
open scoped Topology ContDiff BigOperators
open scoped Topology ContDiff ZeroAtInfty
open scoped Topology ContDiff ZeroAtInfty BigOperators
open scoped Topology
variable {N b : ℕ} (hb : 0 < b) (table : Fin N → Fin b → Option (Rule (Fin N) b))

theorem optionStep_none (c : Configuration (Fin N)) :
    optionStep hb table c = none ↔ lookup hb table c = none := Option.map_eq_none_iff

theorem next_eq_of_optionStep {c d : Configuration (Fin N)}
    (h : optionStep hb table c = some d) : next hb table c = d := by
  unfold optionStep at h
  cases hl : lookup hb table c with
  | none => simp [hl] at h
  | some r =>
    simp only [hl, Option.map_some, Option.some.injEq] at h
    exact (next_eq_of_lookup hb table hl).trans h

theorem reaches_orbit (c₀ : Configuration (Fin N)) (n : ℕ) :
    StateTransition.Reaches (optionStep hb table) c₀ (orbit hb table c₀ n) := by
  induction n with
  | zero => exact Relation.ReflTransGen.refl
  | succ n ih =>
    rw [orbit_succ]
    cases h : lookup hb table (orbit hb table c₀ n) with
    | none => rw [next_eq_of_none hb table h]; exact ih
    | some r =>
      apply ih.tail
      change optionStep hb table (orbit hb table c₀ n) = some _
      rw [optionStep, h, Option.map_some, next_eq_of_lookup hb table h]

theorem orbit_of_reaches {c₀ c : Configuration (Fin N)}
    (h : StateTransition.Reaches (optionStep hb table) c₀ c) :
    ∃ n, orbit hb table c₀ n = c := by
  induction h with
  | refl => exact ⟨0, rfl⟩
  | tail _ he ih =>
    obtain ⟨n, rfl⟩ := ih
    exact ⟨n + 1, next_eq_of_optionStep hb table he⟩

theorem eval_dom_iff_halts (c₀ : Configuration (Fin N)) :
    (StateTransition.eval (optionStep hb table) c₀).Dom ↔ History.Halts hb table c₀ := by
  rw [Part.dom_iff_mem]
  constructor
  · rintro ⟨c, hc⟩
    obtain ⟨hr, hs⟩ := StateTransition.mem_eval.mp hc
    obtain ⟨n, hn⟩ := orbit_of_reaches hb table hr
    exact ⟨n, hn ▸ (optionStep_none hb table c).mp hs⟩
  · rintro ⟨n, hn⟩
    exact ⟨_, StateTransition.mem_eval.mpr
      ⟨reaches_orbit hb table c₀ n, (optionStep_none hb table _).mpr hn⟩⟩

end VelocityDetection.Stacks
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_MachineHistory
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection.MachineHistory
open scoped BigOperators Topology ContDiff
open Set Function Filter
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ContDiff
open scoped Topology ContDiff BigOperators
open scoped Topology ContDiff ZeroAtInfty
open scoped Topology ContDiff ZeroAtInfty BigOperators
open scoped Topology
open Turing Stacks
variable {b N : ℕ} [NeZero b] [NeZero N]

theorem initial_active (M : TM0.Machine (Fin b) (Fin N)) (w : List (Fin b)) :
    (lookup (NeZero.pos b) (table M) (initial w)).isSome :=
  Prelude.lookup_initial (NeZero.pos b) (TapeCodes.table M) 0 0 (TapeCodes.word w)

theorem halts_iff (M : TM0.Machine (Fin b) (Fin N)) (w : List (Fin b)) :
    History.Halts (NeZero.pos b) (table M) (initial w) ↔ (TM0.eval M w).Dom := by
  rw [table, initial, Prelude.halts_initial]
  exact (Stacks.eval_dom_iff_halts (NeZero.pos b) (TapeCodes.table M)
    (TapeCodes.initial w)).symm.trans (TapeCodes.eval_dom_iff M w)

end VelocityDetection.MachineHistory
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_MachineCylinder
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection.MachineCylinder
open scoped BigOperators Topology ContDiff
open Set Function Filter
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ContDiff
open scoped Topology ContDiff BigOperators
open scoped Topology ContDiff ZeroAtInfty
open scoped Topology ContDiff ZeroAtInfty BigOperators
open scoped Topology
open scoped Topology ContDiff BigOperators ZeroAtInfty
open Set Function
open Set Function MeasureTheory
open Turing Stacks
variable {b N : ℕ} [NeZero b] [NeZero N]

theorem contDiff_force (ν : ℝ) (hν : 0 < ν) (M : TM0.Machine (Fin b) (Fin N))
    (w : List (Fin b)) : ContDiff ℝ ∞ (uncurry (force ν M w)) :=
  RoutingArray.contDiff_force (data M w) ν hν _

theorem bounded_force (ν : ℝ) (hν : 0 < ν) (M : TM0.Machine (Fin b) (Fin N))
    (w : List (Fin b)) :
    UniformDerivatives.Bounded (fun _ : Unit => uncurry (force ν M w)) :=
  RoutingArray.force_uniformly_bounded (data M w) ν hν _

theorem force_vertical_independent (ν : ℝ) (M : TM0.Machine (Fin b) (Fin N))
    (w : List (Fin b)) (t : ℝ) (X : Coord 3) (z : ℝ) :
    force ν M w t (update X 2 z) = force ν M w t X :=
  RoutingArray.force_vertical_independent (data M w) ν _ t X z

theorem force_support (ν : ℝ) (hν : 0 < ν) (M : TM0.Machine (Fin b) (Fin N))
    (w : List (Fin b)) (T : ℝ) :
    ∃ K : Set (Coord 2), IsCompact K ∧ ∀ t ∈ Icc (0 : ℝ) T,
      ∀ X : Coord 3, horizontal X ∉ K → force ν M w t X = 0 := by
  obtain ⟨K, hK, hzero⟩ := RoutingArray.force_finiteCylinderSupport (data M w) ν hν
    (initialPoint (N := N) ν w) T
  exact ⟨K, hK, fun t ht => hzero t ht.1 ht.2⟩

theorem contDiff_velocity (ν : ℝ) (hν : 0 < ν) (M : TM0.Machine (Fin b) (Fin N))
    (w : List (Fin b)) : ContDiff ℝ ∞ (uncurry (velocity ν hν M w)) :=
  RoutingArray.contDiff_velocity (data M w) ν hν _

theorem comparisonClass (ν : ℝ) (hν : 0 < ν) (M : TM0.Machine (Fin b) (Fin N))
    (w : List (Fin b)) :
    Cylinder.ComparisonClass (fun t x => velocity ν hν M w t (Cylinder.join x)) (fun _ _ => 0) :=
  RoutingArray.velocity_comparisonClass (data M w) ν hν _

theorem navierStokes (ν : ℝ) (hν : 0 < ν) (M : TM0.Machine (Fin b) (Fin N))
    (w : List (Fin b)) : NavierStokes ν (velocity ν hν M w) (fun _ _ => 0) (force ν M w) :=
  RoutingArray.velocity_NavierStokes (data M w) ν hν _

theorem vertical_component (ν : ℝ) (hν : 0 < ν) (M : TM0.Machine (Fin b) (Fin N))
    (w : List (Fin b)) (t : ℝ) (x : Cylinder.Space) :
    velocity ν hν M w t (Cylinder.join x) 2 =
      RoutingArray.scalarSolution (data M w) ν hν (initialPoint (N := N) ν w) t x.1 := by
  change RoutingArray.scalarSolution (data M w) ν hν _ t
    (horizontal (Observation.join x.1 x.2)) = _
  rw [Observation.horizontal_join]

theorem third_component (ν : ℝ) (hν : 0 < ν) (M : TM0.Machine (Fin b) (Fin N))
    (w : List (Fin b)) (t : ℝ) (ht : 0 ≤ t) :
    (∀ x, 0 ≤ velocity ν hν M w t (Cylinder.join x) 2) ∧
      Integrable (fun x => velocity ν hν M w t (Cylinder.join x) 2) Cylinder.measure := by
  obtain ⟨hpos, hint, _⟩ := RoutingArray.scalarSolution_properties (data M w) ν hν
    (initialPoint (N := N) ν w)
  simp only [vertical_component]
  refine ⟨fun x => hpos t ht x.1, ?_⟩
  have : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) 1)) :=
    ⟨by simp only [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  exact (hint t).comp_fst (volume.restrict (Ioc (0 : ℝ) 1))

theorem detection (ν : ℝ) (hν : 0 < ν) (M : TM0.Machine (Fin b) (Fin N))
    (w : List (Fin b)) :
    Observation.planeEvent (velocity ν hν M w) ↔ (TM0.eval M w).Dom :=
  (HistoryRouting.velocity_detection (by omega : 0 < N + 1) (NeZero.pos b)
    (MachineHistory.table M) w.length (MachineHistory.initial w)
    (MachineHistory.initial_fits (NeZero.pos b) w) ν hν (MachineHistory.initial_active M w)).trans
      (MachineHistory.halts_iff M w)

theorem analytic_result_oai (ν : ℝ) (hν : 0 < ν)
    (M : TM0.Machine (Fin b) (Fin N)) (w : List (Fin b)) :
    ContDiff ℝ ∞ (uncurry (force ν M w)) ∧
    UniformDerivatives.Bounded (fun _ : Unit => uncurry (force ν M w)) ∧
    (∀ t X z, force ν M w t (update X 2 z) = force ν M w t X) ∧
    (∀ T : ℝ, ∃ K : Set (Coord 2), IsCompact K ∧ ∀ t ∈ Icc (0 : ℝ) T,
      ∀ X : Coord 3, horizontal X ∉ K → force ν M w t X = 0) ∧
    ∃ u : VectorField 3,
      ContDiff ℝ ∞ (uncurry u) ∧
      Cylinder.ComparisonClass (fun t x => u t (Cylinder.join x)) (fun _ _ => 0) ∧
      NavierStokes ν u (fun _ _ => 0) (force ν M w) ∧
      (∀ t ≥ 0, (∀ x, 0 ≤ u t (Cylinder.join x) 2) ∧
        Integrable (fun x => u t (Cylinder.join x) 2) Cylinder.measure) ∧
      (Observation.planeEvent u ↔ (TM0.eval M w).Dom) ∧
      (∀ (v : VectorField 3) (q : ScalarField 3),
        Cylinder.ComparisonClass (fun t x => v t (Cylinder.join x))
          (fun t x => q t (Cylinder.join x)) →
        NavierStokes ν v q (force ν M w) →
        ∀ t ≥ 0, (∀ x, v t x = u t x) ∧ (∀ x, q t x = 0)) :=
  ⟨contDiff_force ν hν M w, bounded_force ν hν M w, force_vertical_independent ν M w,
    force_support ν hν M w, velocity ν hν M w, contDiff_velocity ν hν M w,
    comparisonClass ν hν M w, navierStokes ν hν M w, third_component ν hν M w,
    detection ν hν M w, fun _ _ => unique ν hν M w⟩

end VelocityDetection.MachineCylinder
end

end OAI
end

theorem solution : type_of% @OAI.VelocityDetection.MachineCylinder.analytic_result_oai := @OAI.VelocityDetection.MachineCylinder.analytic_result_oai
