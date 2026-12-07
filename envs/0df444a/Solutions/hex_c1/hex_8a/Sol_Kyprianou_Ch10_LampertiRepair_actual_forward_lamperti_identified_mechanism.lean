-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.actual_forward_lamperti_identified_mechanism
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T19:18:20.033926+00:00
-- url     : https://prove2.me/submissions/11073baf-b460-429c-bb79-ba33c7f58e97

import Theorems.hex_7d.hex_e0.Thm_Kyprianou_Ch10_LampertiRepair_actual_forward_volterra_characteristic
import Theorems.hex_2d.hex_7c.Thm_Kyprianou_Ch10_LampertiRepair_branching_mechanism_positive_flow_finite_horizon
import Theorems.hex_01.hex_57.Thm_Kyprianou_Ch10_LampertiRepair_population_laplace_equals_real_mean
import Theorems.hex_53.hex_7d.Thm_Kyprianou_Ch10_LampertiRepair_extended_laplace_mean_continuous_in_parameter
import Theorems.hex_c5.hex_d2.Thm_Kyprianou_Ch10_LampertiRepair_canonical_cumulant_identifies_branching_mechanism
import Definitions.hex_91.hex_92.Def_Kyprianou_Ch10_ConditioningRepairV2
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Instances.NNReal.Lemmas

open MeasureTheory Set Filter Kyprianou.Ch10
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution
    {Ω : Type} [m : MeasurableSpace Ω] (X : Levy.PositiveJumpPaths Ω)
    (hX : Levy.HasLevyLaw X) (T : Mechanism.Parameters) (kill : Ω → Mass)
    (hM : Measurable kill) (hI : IndependentKilling X kill)
    (hK : HasKilledLaplaceExponent X kill T)
    (hψ : Continuous (fun z : ℝ => Mechanism.psi T z.toNNReal))
    (hConvex : ConvexOn ℝ (Ici 0) (fun z : ℝ => Mechanism.psi T z.toNNReal))
    (hGrowth : ∃ C : ℝ, 0 ≤ C ∧ ∀ q : Time, -Mechanism.psi T q ≤ C * (1 + (q : ℝ)))
    (hJoint : Measurable (fun z : Time × Ω => lampertiForward X kill z.2 z.1))
    (hRight : ∀ w t, ContinuousWithinAt (lampertiForward X kill w) (Ici t) t)
    (hExp : ∀ x : Time, 0 < x → Killing.HasExponentialKilling (X.law x) kill T.killing)
    (Y : CSBPRaw Ω) (hLaw : ∀ x : Time, Y.law x = X.law (x : ℝ))
    (hRead : ∀ x : Time, 0 < x → ∀ᵐ w ∂X.law (x : ℝ),
      ∀ t : Time, Y.process t w = lampertiForward X kill w t)
    (hZero : ∀ᵐ w ∂Y.law 0, ∀ t : Time, Y.process t w = 0) :
    HasIdentifiedMechanism Y T := by
  let F (x t q : Time) := ∫ w, (expNegMass q (Y.process t w)).toReal ∂Y.law x
  have hProps (x t : Time) : Continuous (F x t) ∧ Antitone (F x t) ∧ ∀ q, F x t q ∈ Icc 0 1 := by
    letI : IsProbabilityMeasure (Y.law x) := Y.probability x
    exact Kyprianou.Ch10.LampertiRepair.extended_laplace_mean_continuous_in_parameter (Y.law x) (Y.process t) (Y.measurable_coordinate t)
  have hF0 (t q : Time) : F 0 t q = 1 := by
    letI : IsProbabilityMeasure (Y.law 0) := Y.probability 0
    have hZ : (fun w => (expNegMass q (Y.process t w)).toReal) =ᵐ[Y.law 0] fun _ => (1 : ℝ) := by
      filter_upwards [hZero] with w hw
      simp [hw t,expNegMass]
    change (∫ w, (expNegMass q (Y.process t w)).toReal ∂Y.law 0) = _
    rw [integral_congr_ae hZ]
    simp
  have hTransfer (x t q : Time) (hx : 0 < x) :
      F x t q = ∫ w, (expNegMass q (lampertiForward X kill w t)).toReal ∂X.law x := by
    change (∫ w, (expNegMass q (Y.process t w)).toReal ∂Y.law x) = _
    rw [hLaw x]
    apply integral_congr_ae
    filter_upwards [hRead x hx] with w hw
    rw [hw t]
  have hFm (q : Time) : Measurable (fun t : ℝ => F 1 (Real.toNNReal t) q) := by
    let V (t : ℝ × Ω) := (expNegMass q (lampertiForward X kill t.2 t.1.toNNReal)).toReal
    have hKern : Measurable (fun z : Mass => (expNegMass q z).toReal) := by
      unfold expNegMass
      exact (Measurable.ite (measurableSet_singleton (⊤ : Mass)) measurable_const
        (ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
          (ENNReal.measurable_toReal.const_mul (q : ℝ)).neg))).ennreal_toReal
    have hV : Measurable V := hKern.comp
      (hJoint.comp ((measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd))
    letI : IsProbabilityMeasure (X.law 1) := X.probability 1
    have H : Measurable (fun t : ℝ => ∫ w, V (t,w) ∂X.law 1) :=
      hV.stronglyMeasurable.integral_prod_right'.measurable
    convert H using 1
    funext t
    exact hTransfer 1 t.toNNReal q zero_lt_one
  apply Kyprianou.Ch10.LampertiRepair.canonical_cumulant_identifies_branching_mechanism Y T hψ F hProps hFm hF0 (Kyprianou.Ch10.LampertiRepair.population_laplace_equals_real_mean Y)
    (fun q H hq hH => Kyprianou.Ch10.LampertiRepair.branching_mechanism_positive_flow_finite_horizon T hConvex hGrowth q H hq hH)
  intro x hx q t H hq ht htH y hy0 hy
  rw [hTransfer x t.toNNReal q.toNNReal hx]
  exact Kyprianou.Ch10.LampertiRepair.actual_forward_volterra_characteristic X hX T kill hM hI hK hJoint hRight x hx (hExp x hx) q t H hq ht htH y hy0 hy
