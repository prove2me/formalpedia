-- Prove2me | Theorems.hex_1e.hex_0c.Thm_P2M_GlobalTheory_PointTransfer_eval_Hom_partialEval_817b02f5e10b
-- name    : P2M_GlobalTheory_PointTransfer_eval_Hom_partialEval_817b02f5e10b
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T13:30:29.087072+00:00
-- url     : https://prove2.me/theorems/1e0cb464-71c0-467d-8af5-c0ac1c625219
-- title:
--   P2 M Global Theory Point Transfer eval Hom partial Eval 817b02f5e10b: P2 M Global Theory Point Transfer eval Hom partial Eval 817b02f5e10b
-- statement:
--   The P2 M Global Theory Point Transfer eval Hom partial Eval 817b02f5e10b construction uses the P2 M Global Theory Point Transfer eval Hom partial Eval 817b02f5e10b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PolynomialSolvabilityTransferAlgClosedFields.lean#L28-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PolynomialSolvabilityTransferAlgClosedFields.lean#L28-L36

import Mathlib
import Definitions.hex_b0.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolynomialSolvabilityTransferAlgClosedFields
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
open GlobalTheory GlobalTheory.PointTransfer

theorem P2M_GlobalTheory_PointTransfer_eval_Hom_partialEval_817b02f5e10b {F A B σ τ : Type} [CommRing F] [CommRing A] [CommRing B] [Algebra F A]
    [Algebra F B] (ψ : A →ₐ[F] B) (u : σ → A) (y : τ → B) (g : MvPolynomial (σ ⊕ τ) F) :
    eval₂Hom (ψ : A →+* B) y (partialEval u g) = aeval (Sum.elim (fun s => ψ (u s)) y) g := by sorry

alias «GlobalTheory».«PointTransfer».«eval₂Hom_partialEval» := P2M_GlobalTheory_PointTransfer_eval_Hom_partialEval_817b02f5e10b
