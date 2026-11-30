-- Prove2me | solution 2 for Kyprianou.Ch08.StageB.cadlagRunningSupDensePrefixRepresentation
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-23T12:44:06.262247+00:00
-- url     : https://prove2.me/submissions/9379906e-f40d-4b3f-a647-9abaf6383044

import Mathlib
import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
import Theorems.hex_c4.hex_d4.Thm_Kyprianou_Ch08_StageB_runningSup_path_structure_of_cadlag
import Theorems.hex_a9.hex_2c.Thm_Kyprianou_Ch01_cadlag_runningSup_bddAbove
import Theorems.hex_4c.hex_df.Thm_AvramDividend_Classical_dense_timeSup_with_endpoint
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal

theorem solution
    {Ω : Type} [MeasurableSpace Ω]
    (X : ℝ≥0 → Ω → ℝ) (ω : Ω)
    (hc : IsCadlag (fun t => X t ω)) (hX0 : X 0 ω = 0)
    (S : Set ℝ≥0) (hDense : Dense S) (hzero : (0 : ℝ≥0) ∈ S)
    (t : ℝ≥0) :
    runningSup X t ω =
      max (⨆ u : {u : ℝ≥0 // u ∈ S ∧ u ≤ t}, X u.1 ω)
        (X t ω) := by
  have hCompactRange :
      Set.range (fun u : Set.Icc (0 : ℝ≥0) t => X u.1 ω) =
        {z : ℝ | ∃ u : ℝ≥0, u ≤ t ∧ z = X u ω} := by
    ext z
    constructor
    · rintro ⟨u, rfl⟩
      exact ⟨u.1, u.2.2, rfl⟩
    · rintro ⟨u, hu, rfl⟩
      exact ⟨⟨u, ⟨(zero_le : (0 : ℝ≥0) ≤ u), hu⟩⟩, rfl⟩
  have hBound : BddAbove
      (Set.range (fun u : Set.Icc (0 : ℝ≥0) t => X u.1 ω)) := by
    rw [hCompactRange]
    exact Kyprianou.Ch01.cadlag_runningSup_bddAbove
      (fun u => X u ω) hc t
  calc
    runningSup X t ω =
        ⨆ u : Set.Icc (0 : ℝ≥0) t, X u.1 ω :=
          (Kyprianou.Ch08.StageB.runningSup_path_structure_of_cadlag
            X ω hc hX0).2.2 t
    _ = max (⨆ u : {u : ℝ≥0 // u ∈ S ∧ u ≤ t}, X u.1 ω)
          (X t ω) :=
      AvramDividend.Classical.dense_timeSup_with_endpoint
        (fun u => X u ω) (fun u => (hc u).1)
        S hDense hzero t hBound
