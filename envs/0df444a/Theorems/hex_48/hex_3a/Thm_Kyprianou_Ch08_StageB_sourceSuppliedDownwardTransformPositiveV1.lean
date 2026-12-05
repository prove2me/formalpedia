-- Prove2me | Theorems.hex_48.hex_3a.Thm_Kyprianou_Ch08_StageB_sourceSuppliedDownwardTransformPositiveV1
-- name    : Kyprianou.Ch08.StageB.sourceSuppliedDownwardTransformPositiveV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:45:43.305486+00:00
-- url     : https://prove2.me/theorems/483ac285-a4b5-544a-a5da-58c3ed237ae1
-- title:
--   Positive-discount downward passage for the supplied scale family
-- statement:
--   For every strictly positive discount, the largest root is positive and the discounted raw lower passage transform is the Z-scale value minus q/Φ times the W-scale value, for the scale family supplied with the source process.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
import Theorems.hex_dd.hex_90.Thm_Kyprianou_Ch08_StageB_source_result8_1_v2
import Theorems.hex_fd.hex_bf.Thm_AvramDividend_Classical_continuousOn_Ioi_eq_of_laplace_eq
import Mathlib.Tactic.Linarith

open MeasureTheory ProbabilityTheory Set Filter Topology Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.sourceSuppliedDownwardTransformPositiveV1 (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (D : SpectrallyNegativeModel Ω P) (ψ : ℝ → ℝ) (W : ℝ → ℝ → ℝ)
    (hψ : IsLaplaceExponent (SpectrallyNegativeModel.toData P D) ψ)
    (hW : HasSourceScaleFamily ψ W) (q x : ℝ) (hq : 0 < q) :
    0 < Phi ψ q ∧ downExpectation P D.X q x =
      Zscale q (W q) x - q / Phi ψ q * W q x := by sorry
