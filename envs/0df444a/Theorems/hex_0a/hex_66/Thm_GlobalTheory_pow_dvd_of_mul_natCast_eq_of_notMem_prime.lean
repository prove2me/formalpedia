-- Prove2me | Theorems.hex_0a.hex_66.Thm_GlobalTheory_pow_dvd_of_mul_natCast_eq_of_notMem_prime
-- name    : GlobalTheory.pow_dvd_of_mul_natCast_eq_of_notMem_prime
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T20:37:43.081153+00:00
-- url     : https://prove2.me/theorems/0a660a91-2fc8-5116-af7e-7df698678116
-- title:
--   Global Theory: pow dvd of mul nat Cast eq of not Mem prime
-- statement:
--   The Global Theory construction uses the pow dvd of mul nat Cast eq of not Mem prime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/PowDvdOfMulNatCastEqOfNotMemPrime.lean#L7-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/PowDvdOfMulNatCastEqOfNotMemPrime.lean#L7-L34

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_c8.hex_18.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_PowDvdOfMulNatCastEqOfNotMemPrime
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.L2.Col
open GlobalTheory

theorem GlobalTheory.pow_dvd_of_mul_natCast_eq_of_notMem_prime {R : Type} [CommRing R] [IsDomain R] [CharZero R] (I : Ideal R)
    (hI : I.IsPrime) {q : ℕ} (hq : q.Prime) (hqI : (q : R) ∈ I) {s : R} (hs : s ∉ I) :
    ∀ (d i : ℕ) (r : R), s * (i : R) = (q : R) ^ d * r → q ^ d ∣ i := by sorry
