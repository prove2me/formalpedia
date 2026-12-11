-- Prove2me | Theorems.hex_37.hex_4b.Thm_Mata2024_Bridges_completedObservationJointVersion
-- name    : Mata2024.Bridges.completedObservationJointVersion
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T19:05:08.147119+00:00
-- url     : https://prove2.me/theorems/374bacdd-0933-59a1-b485-8eab3b728f02
-- title:
--   Joint raw measurable version of a right-continuous process
-- statement:
--   Joint raw measurable version of a right-continuous process. The statement preserves the exact path and measurability assumptions of the clock reduction.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Mathlib
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem Mata2024.Bridges.completedObservationJointVersion {Ω U : Type} [mΩ : MeasurableSpace Ω] [mU : MeasurableSpace U]
    (P : Measure Ω) (X : Ω → U) (A : ℝ≥0 → Ω → ℝ)
    (hm : ∀ t, Measurable[(mU.comap X) ⊔ MeasurableSpace.generateFrom
      {S : Set Ω | ∃ N : Set Ω, MeasurableSet[mΩ] N ∧ P N = 0 ∧ S ⊆ N}] (A t))
    (hR : ∀ᵐ ω ∂P, ∀ t, ContinuousWithinAt (fun s => A s ω) (Ici t) t) :
    ∃ g : ℝ≥0×U → ℝ, Measurable g ∧ ∀ᵐ ω ∂P, ∀ t, A t ω = g (t,X ω) := by sorry
