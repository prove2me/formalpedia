-- Prove2me | Theorems.hex_11.hex_bd.Thm_GlobalTheory_T_twisted_conj_of_twistedNorm_eq_GL_one_unramified
-- name    : GlobalTheory.T.twisted_conj_of_twistedNorm_eq_GL_one_unramified
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-30T15:53:24.621697+00:00
-- url     : https://prove2.me/theorems/11bd47ae-ec6c-5521-97b1-0f038d7486b6
-- title:
--   T: twisted conj of twisted Norm eq GL one unramified
-- statement:
--   The T construction uses the twisted conj of twisted Norm eq GL one unramified property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistedConjOfTwistedNormEqGLOneUnramifiedStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistedConjOfTwistedNormEqGLOneUnramifiedStatement.lean#L8-L9

import Mathlib
import Definitions.hex_0a.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedConjOfTwistedNormEqGLOneUnramified
import Mathlib
import Definitions.hex_eb.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolySubComm
import Definitions.hex_4b.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedConjOfTwistedNormEqGLOneUnramifiedStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.LKRes GlobalTheory.LKMid
open scoped TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.twisted_conj_of_twistedNorm_eq_GL_one_unramified : ∀ (p : ℕ) [Fact p.Prime] (r : ℕ), 0 < r → ∀ δ δ' : GL (Fin 1) (Qr p r), nrmG (GlobalTheory.LKLoc.sig p (Q0 p) 1 r) r δ = nrmG (GlobalTheory.LKLoc.sig p (Q0 p) 1 r) r δ' → ∃ h : GL (Fin 1) (Qr p r), δ' = h⁻¹ * δ * GlobalTheory.LKLoc.sig p (Q0 p) 1 r h := by sorry
