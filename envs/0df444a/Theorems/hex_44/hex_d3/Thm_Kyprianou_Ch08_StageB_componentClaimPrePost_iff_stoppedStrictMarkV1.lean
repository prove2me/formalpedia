-- Prove2me | Theorems.hex_44.hex_d3.Thm_Kyprianou_Ch08_StageB_componentClaimPrePost_iff_stoppedStrictMarkV1
-- name    : Kyprianou.Ch08.StageB.componentClaimPrePost_iff_stoppedStrictMarkV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:50:24.089886+00:00
-- url     : https://prove2.me/theorems/44d366d9-2147-5cc7-b5ff-73b23e54e6f4
-- title:
--   Component Claim Pre Post_iff_stopped Strict Mark
-- statement:
--   The stated exact supporting identity for competing spectrally negative Lévy components.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_95.hex_bf.Def_Kyprianou_Ch08_StageCFoundation_C
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Theorems.hex_6d.hex_31.Thm_Kyprianou_Ch08_StageB_leftReserveNonnegativeBeforeStrictLowerPassageV1
import Theorems.hex_3a.hex_f8.Thm_Kyprianou_Ch08_StageB_preAtPassage_eq_of_positiveLeftLimitV1
import Theorems.hex_a8.hex_4b.Thm_Kyprianou_Ch08_StageB_competingReserveLeftLimitAndUniqueJumpV1
import Theorems.hex_a4.hex_aa.Thm_Kyprianou_Ch08_StageB_competingReserveRightContinuousV1
import Theorems.hex_02.hex_17.Thm_Kyprianou_Ch08_StageB_p2m810_finite_lower_crossing_value
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Independence.Basic
import Mathlib.Topology.Order.LeftRightLim
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Tactic.Linarith

open MeasureTheory ProbabilityTheory Filter Set Topology Kyprianou.Ch08 Kyprianou.Ch08.StageB AvramDividend.Classical
open scoped NNReal ENNReal BigOperators Classical Topology
set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.componentClaimPrePost_iff_stoppedStrictMarkV1 {Ω : Type} (n : ℕ) (C : CompetingRiskPathData Ω n) (i : Fin n)
    (x : ℝ) (A : Set (ℝ × ℝ)) (w : Ω)
    (hCad : ∀ j : Fin n, ProbabilityTheory.IsCadlag (fun t => C.component j t w)) :
    let Y := shifted C.total x
    let τ := tauMinus Y 0 w
    let L := fun t => Function.leftLim (fun u => Y u w) t
    let Z := fun t => C.component i t w - Function.leftLim (fun u => C.component i u w) t
    (∀ (t : ℝ≥0), 0 < t → Z t ≠ 0 → ∀ j : Fin n, j ≠ i →
      C.component j t w - Function.leftLim (fun u => C.component j u w) t = 0) →
    (∀ (t : ℝ≥0), 0 < t → (t : WithTop ℝ≥0) ≤ τ → Z t ≠ 0 → L t + Z t ≠ 0) →
    (ComponentClaimPrePost n C i x A w ↔
      ∃ t : ℝ≥0, 0 < t ∧ (t : WithTop ℝ≥0) ≤ τ ∧ Z t ≠ 0 ∧
        L t + Z t < 0 ∧ (L t,L t+Z t) ∈ A) := by sorry
