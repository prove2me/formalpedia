-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.actual_splice_mean_compensation
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T14:59:52.397482+00:00
-- url     : https://prove2.me/submissions/8fb03e4b-c993-4c29-a8e8-eed1ee84a50a

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Theorems.hex_5a.hex_32.Thm_Kyprianou_Ch10_LampertiRepair_mean_extension_after_zero_preserves_compensated_exponential
import Theorems.hex_94.hex_18.Thm_Kyprianou_Ch10_LampertiRepair_actual_killed_driver_exponential_test_has_finite_real_moment
import Theorems.hex_94.hex_80.Thm_Kyprianou_Ch10_LampertiRepair_independent_splice_compensator_average_matches_mean_compensator
import Theorems.hex_91.hex_40.Thm_Kyprianou_Ch10_LampertiRepair_mean_extension_preserves_exact_compensation_for_both_endpoint_types

open MeasureTheory ProbabilityTheory Set Filter Function Kyprianou.Ch10
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution {ξ : Type} [MeasurableSpace ξ]
    (X : Levy.PositiveJumpPaths ξ) (ζ : ξ → Mass) (hζ : Measurable ζ)
    (T : Mechanism.Parameters) (hT : HasKilledLaplaceExponent X ζ T) (q : Time)
    (K : ℝ → ℝ) (L : Mass) (zeroEnd : Bool) (a : Time)
    (hK : ∀ s t, IntervalIntegrable K volume s t)
    (hfreeze : L ≠ ⊤ → ∀ t ≥ L.toReal, K t = if zeroEnd then 1 else 0)
    (H : ℝ × ξ → ℝ)
    (hH : ∀ t ≥ 0, ∀ z, H (t,z) =
      if L ≠ ⊤ ∧ zeroEnd = true ∧ L.toReal < t then
        let d := Real.toNNReal (t - L.toReal)
        if (d : Mass) < ζ z then Real.exp (-((q : ℝ) * X.path d z)) else 0
      else K t)
    (ha : Integrable (fun z => H (a,z)) (X.law 0))
    (hJ : Integrable H ((volume.restrict (Ioc 0 (a : ℝ))).prod (X.law 0))) :
    (∫ z, H (a,z) - Mechanism.psi T q * (∫ t in (0:ℝ)..(a : ℝ), H (t,z)) ∂X.law 0) =
      K a - Mechanism.psi T q * (∫ t in (0:ℝ)..(min (a : Mass) L).toReal, K t) := by
  let ψ := Mechanism.psi T q
  letI := X.probability 0
  let G (t : ℝ) := if L ≠ ⊤ ∧ zeroEnd = true ∧ L.toReal < t
    then Real.exp (ψ * (t - L.toReal)) else K t
  have he (t : ℝ) (ht : 0 ≤ t) : (∫ z, H (t,z) ∂X.law 0) = G t := by
    by_cases h : L ≠ ⊤ ∧ zeroEnd = true ∧ L.toReal < t
    · let d := Real.toNNReal (t-L.toReal)
      have hd : (d : ℝ) = t-L.toReal := Real.coe_toNNReal _ (sub_nonneg.mpr h.2.2.le)
      have hI := (Kyprianou.Ch10.LampertiRepair.actual_killed_driver_exponential_test_has_finite_real_moment X ζ hζ T hT 0 d q).2
      have e : (fun z => H (t,z)) = fun z =>
          if (d : Mass) < ζ z then Real.exp (-((q : ℝ) * X.path d z)) else 0 := by
        funext z
        rw [hH t ht z,if_pos h]
      rw [e,show G t = _ from if_pos h]
      simpa only [sub_zero,hd,ψ,mul_comm (t-L.toReal) (Mechanism.psi T q)] using hI
    · have e : (fun z => H (t,z)) = fun _ => K t := by
        funext z
        rw [hH t ht z,if_neg h]
      rw [e,show G t = _ from if_neg h]
      simp
  have hI : (∫ t in (0:ℝ)..(a : ℝ), ∫ z,H (t,z) ∂X.law 0) = ∫ t in (0:ℝ)..(a : ℝ), G t := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le a.coe_nonneg] at ht
    exact he t ht.1
  have h := Kyprianou.Ch10.LampertiRepair.independent_splice_compensator_average_matches_mean_compensator (X.law 0) H (a : ℝ) ψ a.coe_nonneg ha hJ
  dsimp only at h
  rw [h,he _ a.coe_nonneg,hI]
  simpa only [G, ENNReal.ofReal_coe_nnreal] using
    (Kyprianou.Ch10.LampertiRepair.mean_extension_preserves_exact_compensation_for_both_endpoint_types K ψ (a : ℝ) L zeroEnd hK a.coe_nonneg hfreeze)
