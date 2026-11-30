-- Prove2me | Theorems.hex_25.hex_85.Thm_GlobalTheory_T_dbar_adjoint_fibre_operator
-- name    : GlobalTheory.T.dbar_adjoint_fibre_operator
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T11:46:49.169064+00:00
-- url     : https://prove2.me/theorems/2585d431-4479-4771-a502-d7e43e13e643
-- title:
--   T: dbar adjoint fibre operator
-- statement:
--   The T construction uses the dbar adjoint fibre operator property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DbarAdjointFibreOperatorStatement.lean#L8-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DbarAdjointFibreOperatorStatement.lean#L8-L14

import Mathlib
import Definitions.hex_44.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAdjointFibreOperator
import Mathlib
import Definitions.hex_9c.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarEqZeroOfHolomorphic
import Definitions.hex_5d.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAdjointFibreOperatorStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.FlatAcyc
open scoped Real ContDiff
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.dbar_adjoint_fibre_operator : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g : ℕ}
    (τ : E → Matrix (Fin g) (Fin g) ℂ) (h : Pt E g → ℝ) (b : E) (z : Fin g → ℂ)
    (f : (Fin g → ℂ) → Ext (0 + 0 + g)) (hf : Differentiable ℝ f)
    (hh : DifferentiableAt ℝ h (b, z)) (hpos : 0 < h (b, z)),
    dbarV (fun P : Pt E g => f P.2) (b, z) + dbarAdj τ h (fun P : Pt E g => f P.2) (b, z) =
      fibreOp ((2 : ℂ) • imPart τ b) (fun z' => (Real.log (h (b, z')) : ℂ)) f z := by sorry
