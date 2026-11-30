-- Prove2me | Theorems.hex_23.hex_27.Thm_GlobalTheory_T_potential_smooth_in_chart
-- name    : GlobalTheory.T.potential_smooth_in_chart
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T10:57:37.903259+00:00
-- url     : https://prove2.me/theorems/2327691a-70fa-40bd-b9a4-27ee080c333e
-- title:
--   T: potential smooth in chart
-- statement:
--   The T construction uses the potential smooth in chart property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PotentialSmoothInChartStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PotentialSmoothInChartStatement.lean#L7-L8

import Mathlib
import Definitions.hex_e3.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PotentialSmoothInChart
import Definitions.hex_56.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ModelDdcForms
import Definitions.hex_10.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PotentialSmoothInChartStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.IndefiniteRowSideFullHecke.ModelDdcForms MeasureTheory
open scoped ContDiff
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.potential_smooth_in_chart : ∀ {e : ℕ} {X : Type} [TopologicalSpace X] (A : FinHolAtlas e X) (P : LocPot X), IsPotential A P → ∀ ψ : OpenPartialHomeomorph X (Fin e → ℂ), IsCompatChart A ψ → ∀ z ∈ ψ.target, ContDiffAt ℝ ∞ (P.φ (ψ.symm z) ∘ ψ.symm) z := by sorry
