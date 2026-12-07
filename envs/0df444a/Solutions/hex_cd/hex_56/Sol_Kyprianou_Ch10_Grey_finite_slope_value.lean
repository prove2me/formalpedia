-- Prove2me | solution 1 for Kyprianou.Ch10.Grey.finite_slope_value
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T11:44:02.723318+00:00
-- url     : https://prove2.me/submissions/70b66e1e-2bd9-423e-a9a1-a603d27df298

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Theorems.hex_79.hex_1b.Thm_Kyprianou_Ch10_Grey_branching_slope_splits_at_one
import Theorems.hex_66.hex_91.Thm_Kyprianou_Ch10_Bridges_integrated_clock_secant
import Mathlib.Topology.Instances.EReal.Lemmas

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10

theorem solution (T : Mechanism.Parameters) (hM : FiniteLargeJumpFirstMoment T)
    (ρ : ℝ) (hρ : HasRightSlope (Mechanism.psi T) (ρ : EReal)) :
    ρ = -T.drift - (∫ z in Ici (1 : Time), (z : ℝ) ∂T.jumps) := by
  let μ := T.jumps.restrict (Ici (1 : Time))
  have hI : Integrable (fun z : Time => (z : ℝ)) μ := by
    apply (lintegral_ofReal_ne_top_iff_integrable NNReal.continuous_coe.measurable.aestronglyMeasurable
      (Eventually.of_forall fun z : Time => z.coe_nonneg)).mp
    simpa using hM.ne
  have hlarge : Tendsto
      (fun θ : Time => ∫ z in Ici (1 : Time), (1 - Real.exp (-((θ : ℝ)*(z : ℝ))))/(θ : ℝ) ∂T.jumps)
      (nhdsWithin (0 : Time) (Ioi 0))
      (nhds (∫ z in Ici (1 : Time), (z : ℝ) ∂T.jumps)) := by
    simpa only [μ,id_eq, ← integral_div] using Kyprianou.Ch10.Bridges.integrated_clock_secant μ
      (id : Time → Time) measurable_id hI
  obtain ⟨hSplit,hSmall,_⟩ := Kyprianou.Ch10.Grey.branching_slope_splits_at_one T
  have hSlope : Tendsto (fun θ : Time => (Mechanism.psi T θ - Mechanism.psi T 0) / (θ : ℝ))
      (nhdsWithin (0 : Time) (Ioi 0)) (nhds ρ) := by
    apply EReal.tendsto_coe.mp
    simpa only [HasRightSlope,EReal.coe_div,EReal.coe_sub] using hρ
  have hG : Tendsto (fun θ : Time => (T.gaussianVariance : ℝ) * (θ : ℝ) / 2)
      (nhdsWithin (0 : Time) (Ioi 0)) (nhds 0) := by
    have hc : Continuous (fun θ : Time => (T.gaussianVariance : ℝ) * (θ : ℝ) / 2) := by fun_prop
    simpa using hc.continuousAt (x := (0 : Time)).tendsto.mono_left nhdsWithin_le_nhds
  have hh := (((tendsto_const_nhds : Tendsto (fun _ : Time => -T.drift) (nhdsWithin (0 : Time) (Ioi 0)) (nhds (-T.drift))).add hG).add hSmall).sub hlarge
  have hfinal : Tendsto (fun θ : Time => (Mechanism.psi T θ - Mechanism.psi T 0) / (θ : ℝ))
      (nhdsWithin (0 : Time) (Ioi 0)) (nhds (-T.drift - (∫ z in Ici (1 : Time), (z : ℝ) ∂T.jumps))) := by
    have H := hh.congr' (show ∀ᶠ θ : Time in nhdsWithin (0 : Time) (Ioi 0), _ from
      eventually_nhdsWithin_of_forall (fun θ (hθ : θ ∈ Ioi (0 : Time)) => (hSplit θ hθ).symm))
    simpa only [add_zero] using H
  exact tendsto_nhds_unique hSlope hfinal
