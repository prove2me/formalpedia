-- Prove2me | Theorems.hex_11.hex_fb.Thm_GlobalTheory_K5_DlogCoef_smul_mk
-- name    : GlobalTheory.K5.DlogCoef.smul_mk
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:05:42.364147+00:00
-- url     : https://prove2.me/theorems/11fbf718-56cb-4c94-b71d-0167bb0b98d4
-- title:
--   Dlog Coef: smul mk
-- statement:
--   The Dlog Coef construction uses the smul mk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IsDlogCoef.lean#L11-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IsDlogCoef.lean#L11-L16

import Mathlib
import Definitions.hex_1c.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IntegralLocallyConstCochainModPow
import Definitions.hex_88.hex_05.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DerivativeCyclotomicMul
import Definitions.hex_e6.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsDlogCoef
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.K5 Polynomial
noncomputable section
open GlobalTheory GlobalTheory.K5 GlobalTheory.K5.DlogCoef
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem GlobalTheory.K5.DlogCoef.smul_mk (J : Ideal (On p n)) (a b : On p n) :
    a • (Ideal.Quotient.mk J b) = Ideal.Quotient.mk J (a * b) := by sorry
