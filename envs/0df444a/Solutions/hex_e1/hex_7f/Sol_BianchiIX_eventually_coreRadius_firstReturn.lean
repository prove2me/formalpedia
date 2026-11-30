-- Prove2me | solution 1 for BianchiIX.eventually_coreRadius_firstReturn
-- status  : ACCEPTED   (prove)
-- author  : @trppppp
-- created : 2026-11-05T02:07:31.683461+00:00
-- url     : https://prove2.me/submissions/a2ddd838-0b4b-4379-908a-d8a677bb83a5

import Definitions.hex_46.hex_2a.Def_BianchiIX_Dynamics_Normalized
import Definitions.hex_42.hex_57.Def_BianchiIX_Algebra_Projective
import Definitions.hex_e4.hex_2c.Def_BianchiIX_Algebra_Coordinates
import Definitions.hex_75.hex_26.Def_BianchiIX_Algebra_CoreAngle
import Definitions.hex_44.hex_84.Def_BianchiIX_Dynamics_ProjectiveState
import Definitions.hex_30.hex_8e.Def_BianchiIX_Dynamics_MaximalFlow
import Definitions.hex_8f.hex_60.Def_BianchiIX_Dynamics_CoreAngle
import Definitions.hex_38.hex_b2.Def_BianchiIX_Dynamics_CoreCoordinateDifferential
import Definitions.hex_c2.hex_b6.Def_BianchiIX_Dynamics_ProjectiveFlowVariation
import Definitions.hex_b0.hex_88.Def_BianchiIX_Dynamics_CoreEntry
import Definitions.hex_00.hex_1b.Def_BianchiIX_Dynamics_CoreEntryDifferential
import Theorems.hex_e5.hex_9c.Thm_BianchiIX_coreBootstrap_clock_bounds
import Theorems.hex_01.hex_55.Thm_BianchiIX_coreBootstrap_denom_lower
import Theorems.hex_66.hex_cf.Thm_BianchiIX_coreBootstrap_original_clock_lower
import Theorems.hex_75.hex_b2.Thm_BianchiIX_coreBootstrap_radius_closed
import Theorems.hex_6c.hex_7b.Thm_BianchiIX_coreRadius_flow_regular
import Theorems.hex_51.hex_b9.Thm_BianchiIX_eventually_coreRadius_entry_unique
import Theorems.hex_ee.hex_d5.Thm_BianchiIX_eventually_forall_movingInterval
import Theorems.hex_cc.hex_90.Thm_BianchiIX_eventually_no_intermediate_return
import Theorems.hex_84.hex_7b.Thm_BianchiIX_fromProjectiveState_constraint
import Theorems.hex_c2.hex_f6.Thm_BianchiIX_normalizedMaxDomain_contains_Ici_of_constraint
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Module
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Real.Sqrt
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
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral
import Mathlib.Tactic.GCongr
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.Order.OrderClosed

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

section
noncomputable section
open BianchiIX
open Set Filter
open scoped Topology

private theorem BianchiIX.coreRadius_coreRadiusEntry {Y : CoreAngleState} (hk : 1 < Y 0) :
    coreRadius (coreRadiusEntry Y 0) (coreRadiusEntry Y 2) = Y 0 := by
  have hk0 : 0 < Y 0 := lt_trans zero_lt_one hk
  have hsq := Real.sq_sqrt (by nlinarith only [hk] : 0 ≤ Y 0 ^ 2 - 1)
  have he : coreEnergy (coreRadiusEntry Y 0) (coreRadiusEntry Y 2) = Y 0 ^ 2 := by
    dsimp [coreRadiusEntry, coreEnergy]
    nlinarith only [hsq]
  rw [coreRadius, he, Real.sqrt_sq hk0.le]

end
end

section
noncomputable section
open BianchiIX
open Set Filter
open scoped Topology

private theorem BianchiIX.coreRadiusEntry_region {Y : CoreAngleState} (hk : 6 ≤ Y 0)
    (hu : 0 ≤ Y 1 ∧ Y 1 ≤ (1 / 10000) / Y 0)
    (hw : 0 ≤ Y 2 ∧ Y 2 ≤ (1 / 10000) / Y 0) :
    coreRegion (Y 0) (coreRadiusEntry Y) := by
  have hR := coreRadius_coreRadiusEntry (by linarith only [hk] : 1 < Y 0)
  have he := coreRadius_sq (coreRadiusEntry Y 0) (coreRadiusEntry Y 2)
  rw [hR] at he
  refine ⟨?_, le_rfl, hu, ?_⟩
  · rw [← he, sub_self, abs_zero]
    norm_num
  · simpa [coreRadiusEntry] using hw

end
end

/-- A continuous exit branch near a transverse core traversal is the actual first return. -/
theorem solution {Y : CoreAngleState} {τ : CoreAngleState → ℝ} {T : ℝ}
    (hk : 6 ≤ Y 0) (hu : 0 ≤ Y 1 ∧ Y 1 ≤ (1 / 10000) / Y 0)
    (hw : 0 ≤ Y 2 ∧ Y 2 ≤ (1 / 10000) / Y 0) (hT : 0 < T)
    (hτ : τ Y = T) (hcτ : ContinuousAt τ Y)
    (hfirst : IsLeast {t | 0 < t ∧ projectiveOriginalFlow (coreRadiusEntry Y) 0 t 2 = 1} T)
    (hcore : ∀ t ∈ Icc 0 T,
      0 < 1 + normalizedMaxCurve (fromProjectiveState (coreRadiusEntry Y)) 0 t 0 ∧
        coreRegion (Y 0) (projectiveOriginalFlow (coreRadiusEntry Y) 0 t))
    (hhit : ∀ᶠ Z in 𝓝 Y, projectiveOriginalFlow (coreRadiusEntry Z) 0 (τ Z) 2 = 1)
    (huniq : ∀ᶠ q : CoreAngleState × ℝ in 𝓝 (Y, T),
      projectiveOriginalFlow (coreRadiusEntry q.1) 0 q.2 2 = 1 → τ q.1 = q.2) :
    ∀ᶠ Z in 𝓝 Y,
      IsLeast {t | 0 < t ∧ projectiveOriginalFlow (coreRadiusEntry Z) 0 t 2 = 1} (τ Z) ∧
        ∀ t ∈ Icc 0 (τ Z), t ∈ normalizedMaxDomain (fromProjectiveState (coreRadiusEntry Z)) 0 ∧
          0 < 1 + normalizedMaxCurve (fromProjectiveState (coreRadiusEntry Z)) 0 t 0 := by
  have hD : 0 < projectiveStateDenom (coreRadiusEntry Y) :=
    (coreRegion_clock_regular hk (coreRadiusEntry_region hk hu hw)).1
  have hc := fromProjectiveState_constraint (ne_of_gt hD)
  have hpos : 0 < τ Y := by rw [hτ]; exact hT
  have hreg (t : ℝ) (ht : t ∈ Icc 0 T) := coreRadius_flow_regular
    (by linarith only [hk] : 1 < Y 0) hD
    (normalizedMaxDomain_contains_Ici_of_constraint hc 0 ht.1) (hcore t ht).1
  have hregular : ∀ᶠ Z in 𝓝 Y, ∀ t ∈ Icc 0 (τ Z),
      t ∈ normalizedMaxDomain (fromProjectiveState (coreRadiusEntry Z)) 0 ∧
        0 < 1 + normalizedMaxCurve (fromProjectiveState (coreRadiusEntry Z)) 0 t 0 := by
    apply eventually_forall_movingInterval hcτ hpos
    intro t ht
    rw [hτ] at ht
    exact (hreg t ht).1
  have hno : ∀ᶠ Z in 𝓝 Y, ∀ t ∈ Ioo 0 (τ Z), projectiveOriginalFlow (coreRadiusEntry Z) 0 t 2 ≠ 1 := by
    apply eventually_no_intermediate_return hcτ hpos (eventually_coreRadius_entry_unique hk hu hw)
    · rw [hτ]
      exact huniq.mono fun _ h heq => (h heq).symm
    · intro t ht
      rw [hτ] at ht
      exact continuousAt_pi.mp (hreg t ⟨ht.1.le, ht.2.le⟩).2 2
    · intro t ht heq
      rw [hτ] at ht
      exact (not_le_of_gt ht.2) (hfirst.2 ⟨ht.1, heq⟩)
  filter_upwards [hregular, hno, hhit, hcτ.eventually (isOpen_Ioi.mem_nhds hpos)] with Z hr hn hh hp
  refine ⟨⟨⟨hp, hh⟩, ?_⟩, hr⟩
  intro t ht
  by_contra! hlt
  exact hn t ⟨ht.1, hlt⟩ ht.2
