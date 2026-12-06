-- Prove2me | Theorems.hex_0a.hex_07.Thm_GlobalTheory_T_finite_frameCoeffRing_quotient_prime
-- name    : GlobalTheory.T.finite_frameCoeffRing_quotient_prime
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-05T20:08:02.106049+00:00
-- url     : https://prove2.me/theorems/0a077990-7932-5783-bb8f-35b40f67ff5f
-- title:
--   T: finite frame Coeff Ring quotient prime
-- statement:
--   The T construction uses the finite frame Coeff Ring quotient prime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteFrameCoeffRingQuotientPrimeStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteFrameCoeffRingQuotientPrimeStatement.lean#L6-L7

import Mathlib
import Definitions.hex_98.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteFrameCoeffRingQuotientPrime
import Definitions.hex_20.hex_0c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasBlockOfOccurs
import Definitions.hex_2c.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteFrameCoeffRingQuotientPrimeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.ExpFrame
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.finite_frameCoeffRing_quotient_prime : ∀ (l : ℕ) [Fact l.Prime] (ι : Type) (N : ℕ) (F : Frame l ι N), F.Ok → Finite (F.O ⧸ Ideal.span {((l : ℕ) : F.O)}) := by sorry
