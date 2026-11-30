-- Prove2me | Theorems.hex_20.hex_86.Thm_GlobalTheory_T_dualWeylTensorEvaluation_translate_kronecker
-- name    : GlobalTheory.T.dualWeylTensorEvaluation_translate_kronecker
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T02:23:51.853231+00:00
-- url     : https://prove2.me/theorems/20860a4b-e991-5747-bf71-e8c4c4b50a7f
-- title:
--   T: dual Weyl Tensor Evaluation translate kronecker
-- statement:
--   The T construction uses the dual Weyl Tensor Evaluation translate kronecker property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DualWeylTensorEvaluationTranslateKroneckerStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DualWeylTensorEvaluationTranslateKroneckerStatement.lean#L9-L10

import Mathlib
import Definitions.hex_21.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualWeylTensorEvaluationTranslateKronecker
import Definitions.hex_f3.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAdelicOne
import Definitions.hex_07.hex_07.Def_Formalism_LocalToGlobal_CMDeterminantIdeals_StatementG
import Definitions.hex_be.hex_bc.Def_Formalism_PolynomialDimension_WeylDim
import Definitions.hex_30.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualWeylTensorEvaluationTranslateKroneckerStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Formalism.BasicNotions Formalism.L2.Pj GlobalTheory.DualWeyl GlobalTheory.AllWt GlobalTheory.FlatLine GlobalTheory.DefPt MvPolynomial
open scoped Matrix
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.dualWeylTensorEvaluation_translate_kronecker : ∀ (T : Type) [Fintype T] [DecidableEq T] (N : T → ℕ) (la : ∀ t, Fin (N t) → ℕ) (K S : Type) [Field K] [CharZero K] [CommRing S] (φ : K →+* S) (x : TIdx la → K) (g : ∀ t, Matrix (Fin (N t)) (Fin (N t)) K) (y : ∀ t, Matrix (Fin (N t)) (Fin (N t)) S), tval la (fun I => φ (x I)) (fun t => (g t).map φ * y t) = tval la (fun I => φ (((kron fun t => rhoMat (la t) (g t)) *ᵥ x) I)) y := by sorry
