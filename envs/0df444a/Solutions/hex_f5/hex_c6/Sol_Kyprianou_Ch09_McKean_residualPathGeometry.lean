-- Prove2me | solution 1 for Kyprianou.Ch09.McKean.residualPathGeometry
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T22:20:21.787806+00:00
-- url     : https://prove2.me/submissions/f1fac932-e809-4ff8-a4b7-0bf2b9baf633

import Mathlib.Topology.Order.WithTop
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Topology.Algebra.Order.Field

open Set Filter
open scoped NNReal Topology
set_option autoImplicit false

/-- Translating the path after a finite time preserves right continuity
and the needed finite/residual-horizon lower bounds. -/
theorem solution (f : ℝ≥0 → ℝ) (t : ℝ≥0) (T : WithTop ℝ≥0)
    (ht : (t : WithTop ℝ≥0) ≤ T)
    (hf : ∀ s, ContinuousWithinAt f (Ici s) s)
    (hF : ∀ d : ℝ≥0, BddBelow {y : ℝ | ∃ s : ℝ≥0, s ≤ d ∧ y = f s})
    (hT : BddBelow (f '' {s : ℝ≥0 | (s : WithTop ℝ≥0) ≤ T})) :
    let g := fun u : ℝ≥0 => f (t+u) - f t
    g 0 = 0 ∧ (∀ u, ContinuousWithinAt g (Ici u) u) ∧
      (∀ d : ℝ≥0, BddBelow {y : ℝ | ∃ u : ℝ≥0, u ≤ d ∧ y = g u}) ∧
      BddBelow (g '' {u : ℝ≥0 | (u : WithTop ℝ≥0) ≤ T - (t : WithTop ℝ≥0)}) := by
  intro g
  refine ⟨by simp [g],?_,?_,?_⟩
  · intro u
    exact ((hf (t+u)).comp
      (continuous_const.add continuous_id).continuousWithinAt
      (fun _ hu => add_le_add_right (show u ≤ _ from hu) t)).sub continuousWithinAt_const
  · intro d
    obtain ⟨a, ha⟩ := hF (t+d)
    refine ⟨a - f t,?_⟩
    rintro _ ⟨u,hu,rfl⟩
    exact sub_le_sub_right (ha (show f (t+u) ∈
      {y : ℝ | ∃ s : ℝ≥0, s ≤ t+d ∧ y = f s} from
      ⟨t+u, add_le_add_right hu t, rfl⟩)) _
  · obtain ⟨a, ha⟩ := hT
    refine ⟨a-f t,?_⟩
    rintro _ ⟨u,hu,rfl⟩
    have hR : ((t+u : ℝ≥0) : WithTop ℝ≥0) ≤ T := by
      induction T using WithTop.recTopCoe with
      | top => exact le_top
      | coe T =>
        have hu' : (u : WithTop ℝ≥0) ≤ (T : WithTop ℝ≥0) - (t : WithTop ℝ≥0) := hu
        rw [← WithTop.coe_sub, WithTop.coe_le_coe] at hu'
        exact WithTop.coe_le_coe.mpr ((le_tsub_iff_left (WithTop.coe_le_coe.mp ht)).mp hu')
    exact sub_le_sub_right (ha ⟨t+u,hR,rfl⟩) _
