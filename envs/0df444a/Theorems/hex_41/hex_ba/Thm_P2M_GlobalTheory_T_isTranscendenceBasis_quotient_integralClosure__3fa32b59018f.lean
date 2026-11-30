-- Prove2me | Theorems.hex_41.hex_ba.Thm_P2M_GlobalTheory_T_isTranscendenceBasis_quotient_integralClosure__3fa32b59018f
-- name    : P2M_GlobalTheory_T_isTranscendenceBasis_quotient_integralClosure__3fa32b59018f
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T20:55:54.041139+00:00
-- url     : https://prove2.me/theorems/41bad069-69b3-540b-ab32-666cfcdb15e6
-- title:
--   P2 M Global Theory T is Transcendence Basis quotient integral Closure  3fa32b59018f: P2 M Global Theory T is Transcendence Basis quotient integral Closure  3fa32b59018f
-- statement:
--   The P2 M Global Theory T is Transcendence Basis quotient integral Closure  3fa32b59018f construction uses the P2 M Global Theory T is Transcendence Basis quotient integral Closure  3fa32b59018f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsTranscendenceBasisQuotientIntegralClosureStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsTranscendenceBasisQuotientIntegralClosureStatement.lean#L7-L8

import Mathlib
import Definitions.hex_b8.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTranscendenceBasisQuotientIntegralClosure
import Mathlib
import Definitions.hex_81.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DlogRatioVolumeFormNeZero
import Definitions.hex_87.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTranscendenceBasisQuotientIntegralClosureStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PD GlobalTheory.CechDR KaehlerDifferential
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_isTranscendenceBasis_quotient_integralClosure__3fa32b59018f : ∀ (k F K : Type) [Field k] [Field F] [Field K] [Algebra k F] [Algebra k K] [Algebra F K] [IsScalarTower k F K] (A : Subalgebra k F) (B : Subalgebra k K), B = (integralClosure A K).restrictScalars k → ∀ (Q : Ideal B), Q.IsPrime → ∀ (t : A), (∀ (a : A) (b : B), (b : K) = algebraMap F K a → (b ∈ Q ↔ t ∣ a)) → ∀ (m : ℕ) (y : Fin m → A), IsTranscendenceBasis k (fun j => Ideal.Quotient.mk (Ideal.span {t}) (y j)) → ∀ y' : Fin m → B, (∀ j, (y' j : K) = algebraMap F K (y j)) → IsTranscendenceBasis k (fun j => Ideal.Quotient.mk Q (y' j)) := by sorry

alias «GlobalTheory».«T».«isTranscendenceBasis_quotient_integralClosure'» := P2M_GlobalTheory_T_isTranscendenceBasis_quotient_integralClosure__3fa32b59018f
