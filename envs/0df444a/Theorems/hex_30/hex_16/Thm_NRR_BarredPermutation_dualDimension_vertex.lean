-- Prove2me | Theorems.hex_30.hex_16.Thm_NRR_BarredPermutation_dualDimension_vertex
-- name    : NRR.BarredPermutation.dualDimension_vertex
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:19:48.445929+00:00
-- url     : https://prove2.me/theorems/3016b2ad-35db-5053-9b62-69ec5876008f
-- title:
--   Barred Permutation: dual Dimension vertex
-- statement:
--   The Barred Permutation construction uses the dual Dimension vertex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/BarredPermutation.lean#L224-L230
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/BarredPermutation.lean#L224-L230

import Mathlib
import Definitions.hex_90.hex_44.Def_NRR_PrimeModel_PrimeSymmetry
import Definitions.hex_c1.hex_9b.Def_NRR_PrimePolyhedron_FoxNeuwirth_BarredPermutation
set_option autoImplicit true
open NRR
open scoped BigOperators
variable {p : ℕ}
open NRR.BarredPermutation

theorem NRR.BarredPermutation.dualDimension_vertex
    (c : BarredPermutation p) (hp0 : 0 < p)
    (hc : c.IsVertex) :
    c.dualDimension = 0 := by sorry
