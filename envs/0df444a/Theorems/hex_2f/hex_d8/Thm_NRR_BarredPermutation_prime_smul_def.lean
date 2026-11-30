-- Prove2me | Theorems.hex_2f.hex_d8.Thm_NRR_BarredPermutation_prime_smul_def
-- name    : NRR.BarredPermutation.prime_smul_def
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:09:09.177014+00:00
-- url     : https://prove2.me/theorems/2fd8592d-3fe4-5388-a617-efec297000e3
-- title:
--   Barred Permutation: prime smul def
-- statement:
--   The Barred Permutation construction uses the prime smul def property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/BarredPermutation.lean#L246-L250
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/BarredPermutation.lean#L246-L250

import Mathlib
import Definitions.hex_90.hex_44.Def_NRR_PrimeModel_PrimeSymmetry
import Definitions.hex_c1.hex_9b.Def_NRR_PrimePolyhedron_FoxNeuwirth_BarredPermutation
set_option autoImplicit true
open NRR
open scoped BigOperators
variable {p : ℕ}
open NRR.BarredPermutation

theorem NRR.BarredPermutation.prime_smul_def
    (hp : Nat.Prime p) (g : PrimeSymmetry hp)
    (c : BarredPermutation p) :
    g • c = c.relabel (PrimeSymmetry.toPerm hp g) := by sorry

attribute [defeq] NRR.BarredPermutation.prime_smul_def
