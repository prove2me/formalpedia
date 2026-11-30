-- Prove2me | Theorems.hex_1d.hex_3f.Thm_GlobalTheory_VertChart_smooth_at
-- name    : GlobalTheory.VertChart.smooth_at
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T13:01:16.928269+00:00
-- url     : https://prove2.me/theorems/1d3fcee0-88fe-588d-932d-c7dc7af2b096
-- title:
--   Vert Chart: smooth at
-- statement:
--   The Vert Chart construction uses the smooth at property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagChartWeightCurvature.lean#L86-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagChartWeightCurvature.lean#L86-L91

import Mathlib
import Definitions.hex_b9.hex_f9.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HodgeFrameGram
import Definitions.hex_6e.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagChartWeightCurvature
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Complex ComplexConjugate GlobalTheory.HermFrame GlobalTheory.IndefiniteRowSideFullHecke.HodgeFrameGram Filter Topology
open scoped ComplexOrder ContDiff
noncomputable section
open GlobalTheory GlobalTheory.VertChart
variable {n : ℕ}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
  [IsScalarTower ℝ ℂ E] {ι : Type} [Fintype ι]
variable {n : ℕ} {U : Set (ι → ℂ)} {H : (ι → ℂ) → Matrix (Fin n) (Fin n) ℂ} {Y : Set E}
  {π : E → ι → ℂ} {A e : E → Matrix (Fin n) (Fin n) ℂ}

theorem GlobalTheory.VertChart.smooth_at (hF : IsFlagFamily Y U π A) (hE : IsUnitaryFlagFrame Y H π A e) {y : E}
    (hy : y ∈ Y) : MContDiffAt 1 A y ∧ MContDiffAt 1 e y := by sorry
