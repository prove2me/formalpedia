-- Prove2me | solution 1 for BianchiIX.coreWallArrivalDifferential_correction
-- status  : ACCEPTED   (prove)
-- author  : @trppppp
-- created : 2026-11-05T02:04:44.42502+00:00
-- url     : https://prove2.me/submissions/62256edd-5327-4d95-ab4f-a453d52d3570

import Definitions.hex_75.hex_26.Def_BianchiIX_Algebra_CoreAngle
import Definitions.hex_8f.hex_60.Def_BianchiIX_Dynamics_CoreAngle
import Definitions.hex_38.hex_b2.Def_BianchiIX_Dynamics_CoreCoordinateDifferential
import Definitions.hex_c2.hex_b6.Def_BianchiIX_Dynamics_ProjectiveFlowVariation
import Definitions.hex_a9.hex_89.Def_BianchiIX_Dynamics_CoreFlowVariation
import Definitions.hex_b0.hex_88.Def_BianchiIX_Dynamics_CoreEntry
import Definitions.hex_e3.hex_f8.Def_BianchiIX_Dynamics_CoreExitFactor
import Definitions.hex_06.hex_7e.Def_BianchiIX_Dynamics_CoreExitEvents
import Theorems.hex_e5.hex_9c.Thm_BianchiIX_coreBootstrap_clock_bounds
import Theorems.hex_01.hex_55.Thm_BianchiIX_coreBootstrap_denom_lower
import Theorems.hex_66.hex_cf.Thm_BianchiIX_coreBootstrap_original_clock_lower
import Theorems.hex_75.hex_b2.Thm_BianchiIX_coreBootstrap_radius_closed
import Theorems.hex_61.hex_35.Thm_BianchiIX_coreRegion_exit_transverse
import Theorems.hex_02.hex_64.Thm_BianchiIX_coreWall_event_projection
import Theorems.hex_a4.hex_99.Thm_BianchiIX_core_section_tangent_correction
import Theorems.hex_84.hex_7b.Thm_BianchiIX_fromProjectiveState_constraint
import Theorems.hex_b2.hex_26.Thm_BianchiIX_normalized_constraint_constant
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Module
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.FDeriv.Partial
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Data.Real.Basic
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral
import Mathlib.Tactic.GCongr
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.Order.IntermediateValue

noncomputable section
open BianchiIX
open Set Filter
open scoped Topology

section
noncomputable section
open BianchiIX

private theorem BianchiIX.coreRadius_sq (m v : ℝ) : coreRadius m v ^ 2 = coreEnergy m v :=
  Real.sq_sqrt (by unfold coreEnergy; positivity)

end
end

section
noncomputable section
open BianchiIX
open Set Filter
open scoped Topology

private theorem BianchiIX.normalizedMaxCurve_constraint {x : NormalizedState} {t₀ t : ℝ}
    (ht : t ∈ normalizedMaxDomain x t₀) :
    stateConstraint (normalizedMaxCurve x t₀ t) = stateConstraint x := by
  simpa only [normalizedMaxCurve_initial] using
    normalized_constraint_constant (convex_normalizedMaxDomain x t₀)
      (fun _ hu => hasDerivAt_normalizedMaxCurve hu) (initial_mem_normalizedMaxDomain x t₀) ht

end
end

section
noncomputable section
open BianchiIX
open Set Filter
open scoped Topology

private theorem BianchiIX.coreRegion_radius_bounds {k : ℝ} {y : ProjectiveState} (hk : 6 ≤ k) (hy : coreRegion k y) :
    99 / 100 * k ≤ coreRadius (y 0) (y 2) ∧ coreRadius (y 0) (y 2) ≤ 101 / 100 * k :=
  coreBootstrap_radius_closed hk (Real.sqrt_nonneg _)
    (by rw [coreRadius_sq]; exact hy.1)

end
end

section
noncomputable section
open BianchiIX
open Set Filter
open scoped Topology

private theorem BianchiIX.coreRegion_wall_bounds {k : ℝ} {y : ProjectiveState} (hy : coreRegion k y) :
    (0 ≤ y 1 ∧ y 1 ≤ (1 / 10000) / k) ∧ (0 ≤ y 3 ∧ y 3 ≤ (1 / 10000) / k) := by
  have hv0 : 0 < y 2 := lt_of_lt_of_le zero_lt_one hy.2.1
  have hw0 : 0 ≤ y 3 := (mul_nonneg_iff_of_pos_left hv0).mp hy.2.2.2.1
  exact ⟨hy.2.2.1, hw0, (le_mul_of_one_le_left hw0 hy.2.1).trans hy.2.2.2.2⟩

end
end

section
noncomputable section
open BianchiIX
open Set

private theorem BianchiIX.coreRegion_clock_regular {k : ℝ} {y : ProjectiveState}
    (hk : 6 ≤ k) (hy : coreRegion k y) :
    0 < projectiveStateDenom y ∧
      0 < coreClockFactor (coreRadius (y 0) (y 2)) (y 1) (y 3) ∧
        0 < coreOriginalClockRate y := by
  have hk0 : 0 < k := by linarith only [hk]
  have hr := coreRegion_radius_bounds hk hy
  obtain ⟨hu, hw⟩ := coreRegion_wall_bounds hy
  have hD := coreBootstrap_denom_lower (m := y 0) (v := y 2) hk hu hw
  have hd := (coreBootstrap_clock_bounds hk hr.1 hu hw).1
  have hrate := coreBootstrap_original_clock_lower hk hr (zero_le_one.trans hy.2.1) hu hw
  exact ⟨lt_of_lt_of_le (by norm_num) hD, lt_of_lt_of_le (by norm_num) hd,
    lt_of_lt_of_le (one_div_pos.mpr hk0) hrate⟩

end
end

/-- The event derivative and the fixed-angle variation give exactly the exit factor in (B.38). -/
theorem solution {k : ℝ} {y : ProjectiveState} {t₀ t : ℝ}
    (hk : 6 ≤ k) (hD : 0 < projectiveStateDenom y)
    (ht : t ∈ normalizedMaxDomain (fromProjectiveState y) t₀)
    (hA : 0 < 1 + normalizedMaxCurve (fromProjectiveState y) t₀ t 0)
    (hy : coreRegion k (projectiveOriginalFlow y t₀ t))
    (hV : projectiveOriginalFlow y t₀ t 2 = 1) (hM : projectiveOriginalFlow y t₀ t 0 < 1)
    (w : ProjectiveState) :
    let b := projectiveOriginalFlow y t₀ t
    let q := coreProjectedFlowVariation y t₀ t w 0
    fderiv ℝ projectiveCoreAngle b (projectiveWallArrivalDifferential y t₀ t w) =
        -q / (coreRadius (b 0) (b 2) * (-Real.tanh (projectiveCoreAngle b) +
          coreAngleField (projectiveCoreAngle b) (toCoreAngleState b) 0 / coreRadius (b 0) (b 2))) ∧
      (fderiv ℝ toCoreAngleState b (projectiveWallArrivalDifferential y t₀ t w)) 0 =
        coreExitRadialFactor b * q := by
  intro b q
  have hc : stateConstraint (normalizedMaxCurve (fromProjectiveState y) t₀ t) = 1 :=
    (normalizedMaxCurve_constraint ht).trans (fromProjectiveState_constraint (ne_of_gt hD))
  have hv : 0 < b 2 := by change 0 < projectiveOriginalFlow y t₀ t 2; rw [hV]; norm_num
  have hreg := coreRegion_exit_transverse hk hy hV hM
  have hd := (coreRegion_clock_regular hk hy).2.1
  have H := coreWall_event_projection (ne_of_gt hA) hc hv (ne_of_gt hd) (ne_of_lt hreg.1)
    (fderiv ℝ fromProjectiveState y w)
  change (projectiveWallArrivalDifferential y t₀ t w) 2 = 0 ∧
    coreClockProjection b (projectiveWallArrivalDifferential y t₀ t w) =
      coreProjectedFlowVariation y t₀ t w at H
  have H' := core_section_tangent_correction hv (ne_of_lt hreg.2)
    (projectiveWallArrivalDifferential y t₀ t w) H.1
  simpa only [H.2] using H'
