-- Prove2me | Theorems.hex_18.hex_da.Thm_GlobalTheory_T_boundary_form_eq_block_minus_low
-- name    : GlobalTheory.T.boundary_form_eq_block_minus_low
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T13:11:23.24028+00:00
-- url     : https://prove2.me/theorems/18dabe23-3236-540b-8f68-7d79c637367b
-- title:
--   T: boundary form eq block minus low
-- statement:
--   The T construction uses the boundary form eq block minus low property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BoundaryFormEqBlockMinusLowStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BoundaryFormEqBlockMinusLowStatement.lean#L7-L8

import Mathlib
import Definitions.hex_e4.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundaryFormEqBlockMinusLow
import Mathlib
import Definitions.hex_b1.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperFact
import Definitions.hex_0a.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundaryFormEqBlockMinusLowStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.FlagPoly GlobalTheory.FlagForm Formalism.DegreeFormula
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.boundary_form_eq_block_minus_low : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (N j : ℕ) (τ : ι), (bcForm τ : FormPol ι N) = blkForm j τ - toForm (pLow j τ 1 : Pol ι N) := by sorry
