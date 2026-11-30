-- Prove2me | solution 1 for GlobalTheory.T.superconnection_differentiable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T13:47:57.839635+00:00
-- url     : https://prove2.me/submissions/5de10afb-aafa-4d31-b332-0a07e83a201a

import Mathlib
import Definitions.hex_76.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnectionDifferentiable
import Mathlib
import Definitions.hex_2f.hex_55.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TranslationInv_27ddeabb7aac02dc
import Definitions.hex_98.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullFullL
import Definitions.hex_f8.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnectionDifferentiableStatement
import Theorems.hex_40.hex_aa.Thm_GlobalTheory_SuperconnDiff_superconn_differentiableAt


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
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {g m : ℕ} {B : Set E} {τ : E → Matrix (Fin g) (Fin g) ℂ} {M : Submodule ℤ (Fl g)} {j : Fl g → Pt E g → ℂ} {h : Pt E g → ℝ}, IsDatum B τ M j h → ∀ (β : Fin m → E) {b : E}, b ∈ B → ∀ (G : (Fin g → ℂ) → Ext (m + m + g)), ContDiff ℝ ∞ G → ∀ (u : ℝ) (z : Fin g → ℂ), DifferentiableAt ℝ (superconn τ h β u fun P => G P.2) (b, z) := by
  first | exact @GlobalTheory.SuperconnDiff.superconn_differentiableAt | exact GlobalTheory.SuperconnDiff.superconn_differentiableAt | (intros; apply GlobalTheory.SuperconnDiff.superconn_differentiableAt <;> assumption)
end _root_.GlobalTheory.T
