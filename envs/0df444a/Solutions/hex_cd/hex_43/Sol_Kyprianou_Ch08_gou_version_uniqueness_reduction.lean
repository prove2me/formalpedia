-- Prove2me | solution 1 for Kyprianou.Ch08.gou_version_uniqueness_reduction
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-11-30T13:44:20.006757+00:00
-- url     : https://prove2.me/submissions/a25bfb9c-38dc-420f-a839-a879dd85d23e

import Mathlib
import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
import Theorems.hex_b0.hex_5c.Thm_Kyprianou_Ch08_ae_null_of_pointwise_agreement
import Theorems.hex_38.hex_70.Thm_Kyprianou_Ch08_countable_union_null
import Theorems.hex_d8.hex_bc.Thm_Kyprianou_Ch08_right_cont_dense_transfer
import Theorems.hex_59.hex_1d.Thm_Kyprianou_Ch08_cadlag_version_uniqueness_core
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
set_option autoImplicit false
theorem solution : Kyprianou.Ch08.StageB.technicalGOUVersionUniqueness := by
  intro Ω _ P _ I J hI hJ hag
  have hrcI : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      ContinuousWithinAt (fun s : ℝ≥0 => I s ω) (Set.Ici t) t := by
    filter_upwards [hI] with ω hω
    intro t
    exact (hω t).1
  have hrcJ : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      ContinuousWithinAt (fun s : ℝ≥0 => J s ω) (Set.Ici t) t := by
    filter_upwards [hJ] with ω hω
    intro t
    exact (hω t).1
  exact Kyprianou.Ch08.cadlag_version_uniqueness_core P hrcI hrcJ hag
