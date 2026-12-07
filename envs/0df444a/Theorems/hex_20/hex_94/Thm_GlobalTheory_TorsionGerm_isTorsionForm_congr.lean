-- Prove2me | Theorems.hex_20.hex_94.Thm_GlobalTheory_TorsionGerm_isTorsionForm_congr
-- name    : GlobalTheory.TorsionGerm.isTorsionForm_congr
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T19:28:51.686699+00:00
-- url     : https://prove2.me/theorems/20946897-8377-563e-bdb8-68177162e177
-- title:
--   Torsion Germ: is Torsion Form congr
-- statement:
--   The Torsion Germ construction uses the is Torsion Form congr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsTorsionFormCongrOfEventuallyEq.lean#L74-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsTorsionFormCongrOfEventuallyEq.lean#L74-L82

import Mathlib
import Definitions.hex_9b.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsTateZero
import Definitions.hex_9c.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTorsionFormCongrOfEventuallyEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Set Filter Topology
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open GlobalTheory.TorsionForm
open GlobalTheory GlobalTheory.TorsionGerm
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g n : ℕ}
  {τ τ' : E → Matrix (Fin g) (Fin g) ℂ}

theorem GlobalTheory.TorsionGerm.isTorsionForm_congr (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] (g n : ℕ)
    (τ τ' : E → Matrix (Fin g) (Fin g) ℂ) (M : Submodule ℤ (Fl g)) (j : Fl g → Pt E g → ℂ)
    (h : Pt E g → ℝ) (β : Fin n → E) (b : E) (T : Ext (n + n)) (hτ : τ =ᶠ[𝓝 b] τ')
    (H : IsTorsionForm τ M j h β b T) : IsTorsionForm τ' M j h β b T := by sorry
