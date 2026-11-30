-- Prove2me | Theorems.hex_2e.hex_69.Thm_GlobalTheory_mem_minimalPrimes_of_disjoint_nonZeroDivisors
-- name    : GlobalTheory.mem_minimalPrimes_of_disjoint_nonZeroDivisors
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T12:40:03.457095+00:00
-- url     : https://prove2.me/theorems/2e69a247-bd6f-5557-bd23-d3f135c92d79
-- title:
--   Global Theory: mem minimal Primes of disjoint non Zero Divisors
-- statement:
--   The Global Theory construction uses the mem minimal Primes of disjoint non Zero Divisors property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FractionRingAwayEtaleDedekindArtinianReduced.lean#L6-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FractionRingAwayEtaleDedekindArtinianReduced.lean#L6-L30

import Mathlib
import Definitions.hex_02.hex_27.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsReducedAlgebraOfSmoothOfIsNoetherianRing
import Definitions.hex_f1.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FractionRingAwayEtaleDedekindArtinianReduced
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory

theorem GlobalTheory.mem_minimalPrimes_of_disjoint_nonZeroDivisors {R : Type} [CommRing R] [IsReduced R]
    [IsNoetherianRing R] (p : Ideal R) [p.IsPrime] (hp : Disjoint (p : Set R) (nonZeroDivisors R)) :
    p ∈ minimalPrimes R := by sorry
