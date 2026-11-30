-- Prove2me | Theorems.hex_37.hex_0c.Thm_NRR_FoxNeuwirth_prime_dvd_shuffleMultiplicity
-- name    : NRR.FoxNeuwirth.prime_dvd_shuffleMultiplicity
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:16:05.140084+00:00
-- url     : https://prove2.me/theorems/370ca427-54ad-59f9-9747-d4ae7184f9b8
-- title:
--   Fox Neuwirth: prime dvd shuffle Multiplicity
-- statement:
--   The Fox Neuwirth construction uses the prime dvd shuffle Multiplicity property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/PrimeBoundary.lean#L59-L63
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/PrimeBoundary.lean#L59-L63

import Definitions.hex_c1.hex_9b.Def_NRR_PrimePolyhedron_FoxNeuwirth_BarredPermutation
import Definitions.hex_0d.hex_c8.Def_NRR_PrimePolyhedron_FoxNeuwirth_PrimeBoundary
set_option autoImplicit true
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
open NRR
variable {p k : ℕ}
open NRR.FoxNeuwirth

theorem NRR.FoxNeuwirth.prime_dvd_shuffleMultiplicity
    (hp : Nat.Prime p) (hk0 : 0 < k) (hkp : k < p) :
    p ∣ shuffleMultiplicity p k := by sorry
