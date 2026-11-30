-- Prove2me | Theorems.hex_2c.hex_bd.Thm_PositivityTheory_KB_LocalOverlapAverage_SimpM_det_ne
-- name    : PositivityTheory.KB.LocalOverlapAverage.SimpM.det_ne
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T23:27:48.338185+00:00
-- url     : https://prove2.me/theorems/2cbd861a-b627-5c25-84ce-6d542b4b42ac
-- title:
--   Simp M: det ne
-- statement:
--   The Simp M construction uses the det ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/CompactLocalSets/SimpBdM.lean#L179-L181
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/CompactLocalSets/SimpBdM.lean#L179-L181

import Mathlib
import Definitions.hex_70.hex_10.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_CompactLocalSets_SimpBdM
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open scoped ENNReal NNReal
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.LocalOverlapAverage PositivityTheory.KB.LocalOverlapAverage.SimpM
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

theorem PositivityTheory.KB.LocalOverlapAverage.SimpM.det_ne {q : ℕ} (A : Fin (q + 1) → V ≃L[ℝ] V) (i : Fin (q + 1)) :
    LinearMap.det ((A i : V →L[ℝ] V) : V →ₗ[ℝ] V) ≠ 0 := by sorry
