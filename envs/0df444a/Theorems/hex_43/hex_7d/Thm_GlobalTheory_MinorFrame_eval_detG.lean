-- Prove2me | Theorems.hex_43.hex_7d.Thm_GlobalTheory_MinorFrame_eval_detG
-- name    : GlobalTheory.MinorFrame.eval_detG
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-24T18:26:25.698071+00:00
-- url     : https://prove2.me/theorems/437dd94e-8ac7-4fa8-9c36-3b4b85cb92a3
-- title:
--   Minor Frame: eval det G
-- statement:
--   The Minor Frame construction uses the eval det G property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DetGNeZero.lean#L26-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DetGNeZero.lean#L26-L34

import Mathlib
import Definitions.hex_a7.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProdMinorsMemInv
import Definitions.hex_82.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetGNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open GlobalTheory GlobalTheory.MinorFrame
variable {ι : Type}

theorem GlobalTheory.MinorFrame.eval_detG [Fintype ι] (a : ℕ) (n : ι → ℕ) (g : ι → Matrix (Fin a) (Fin a) ℂ) :
    eval (fun v : ι × Fin a × Fin a => g v.1 v.2.1 v.2.2) (detG a n) = detChar n g := by sorry
