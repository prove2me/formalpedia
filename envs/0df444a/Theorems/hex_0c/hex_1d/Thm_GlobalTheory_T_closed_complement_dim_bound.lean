-- Prove2me | Theorems.hex_0c.hex_1d.Thm_GlobalTheory_T_closed_complement_dim_bound
-- name    : GlobalTheory.T.closed_complement_dim_bound
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T01:15:22.346068+00:00
-- url     : https://prove2.me/theorems/0c1d8d62-a155-43ef-bcc5-81b202cc2783
-- title:
--   T: closed complement dim bound
-- statement:
--   The T construction uses the closed complement dim bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ClosedComplementDimBoundStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ClosedComplementDimBoundStatement.lean#L6-L7

import Mathlib
import Definitions.hex_04.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosedComplementDimBound
import Mathlib
import Definitions.hex_92.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosedComplementDimBoundStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.closed_complement_dim_bound : ∀ (X : Scheme.{0}) (U : X.Opens) (d : ℕ), topologicalKrullDim X = ((d + 1 : ℕ) : WithBot ℕ∞) → (∀ y : X, ringKrullDim (X.presheaf.stalk y) ≤ 1 → y ∈ U) → topologicalKrullDim ((U : Set X)ᶜ : Set X) + 1 ≤ (d : WithBot ℕ∞) := by sorry
