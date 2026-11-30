-- Prove2me | Theorems.hex_11.hex_4f.Thm_P2M_GlobalTheory_ChTwoBlockDiag_mdbar_blockDiagonal__4240ea35b800
-- name    : P2M_GlobalTheory_ChTwoBlockDiag_mdbar_blockDiagonal__4240ea35b800
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T13:25:51.937177+00:00
-- url     : https://prove2.me/theorems/114f20d6-4650-4772-90d4-16b723147628
-- title:
--   P2 M Global Theory Ch Two Block Diag mdbar block Diagonal  4240ea35b800: P2 M Global Theory Ch Two Block Diag mdbar block Diagonal  4240ea35b800
-- statement:
--   The P2 M Global Theory Ch Two Block Diag mdbar block Diagonal  4240ea35b800 construction uses the P2 M Global Theory Ch Two Block Diag mdbar block Diagonal  4240ea35b800 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChTwoBlockDiagonalSum.lean#L20-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChTwoBlockDiagonalSum.lean#L20-L27

import Mathlib
import Definitions.hex_80.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExtFormAdjEqNegSecondForm
import Definitions.hex_be.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChTwoBlockDiagonalSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter Topology GlobalTheory.HermFrame
open GlobalTheory GlobalTheory.ChTwoBlockDiag
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
  [IsScalarTower ℝ ℂ E] {ι : Type} [DecidableEq ι] {μ : ι → ℕ}

theorem P2M_GlobalTheory_ChTwoBlockDiag_mdbar_blockDiagonal__4240ea35b800 (A : ∀ τ, E → Matrix (Fin (μ τ)) (Fin (μ τ)) ℂ) (z ξ : E) :
    mdbar (fun x => blockDiagonal' fun τ => A τ x) z ξ =
      blockDiagonal' fun τ => mdbar (A τ) z ξ := by sorry

alias «GlobalTheory».«ChTwoBlockDiag».«mdbar_blockDiagonal'» := P2M_GlobalTheory_ChTwoBlockDiag_mdbar_blockDiagonal__4240ea35b800
