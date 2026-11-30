-- Prove2me | Theorems.hex_43.hex_26.Thm_GlobalTheory_T_curvature_pullback_one_vector
-- name    : GlobalTheory.T.curvature_pullback_one_vector
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T13:33:30.095368+00:00
-- url     : https://prove2.me/theorems/43266f01-8492-44af-b249-0bd82aa892d7
-- title:
--   T: curvature pullback one vector
-- statement:
--   The T construction uses the curvature pullback one vector property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CurvaturePullbackOneVectorStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CurvaturePullbackOneVectorStatement.lean#L10-L11

import Mathlib
import Definitions.hex_8d.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CurvaturePullbackOneVector
import Mathlib
import Definitions.hex_2f.hex_55.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TranslationInv_27ddeabb7aac02dc
import Definitions.hex_98.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullFullL
import Definitions.hex_1b.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CurvaturePullbackOneVectorStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Set Filter Topology
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.OneVec
open scoped Real ContDiff
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.curvature_pullback_one_vector : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {g n : ℕ} {B : Set E} {τ : E → Matrix (Fin g) (Fin g) ℂ} {M : Submodule ℤ (Fl g)} {j : Fl g → Pt E g → ℂ} {h : Pt E g → ℝ}, IsDatum B τ M j h → ∀ (β : Fin n → E) (a : Fin n → ℂ) {b : E}, b ∈ B → ∀ (S : Finset (Fin (1 + 1))) (G : (Fin g → ℂ) → Ext (n + n + g)), ContDiff ℝ ∞ G → ∀ (u : ℝ) (z : Fin g → ℂ), curv τ h ![∑ i, a i • β i] b u (fun y => lamL S (pullFullL a (G y))) z = lamL S (pullFullL a (curv τ h β b u G z)) := by sorry
