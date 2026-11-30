-- Prove2me | Theorems.hex_0d.hex_32.Thm_NRR_BarredPermutation_sameBlock_relabel
-- name    : NRR.BarredPermutation.sameBlock_relabel
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:09:08.973261+00:00
-- url     : https://prove2.me/theorems/0d3284ce-bff1-5750-bb1d-42517aa90e47
-- title:
--   Barred Permutation: same Block relabel
-- statement:
--   The Barred Permutation construction uses the same Block relabel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/BarredPermutation.lean#L111-L115
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/BarredPermutation.lean#L111-L115

import Mathlib
import Definitions.hex_90.hex_44.Def_NRR_PrimeModel_PrimeSymmetry
import Definitions.hex_c1.hex_9b.Def_NRR_PrimePolyhedron_FoxNeuwirth_BarredPermutation
set_option autoImplicit true
open NRR
open scoped BigOperators
variable {p : ℕ}
open NRR.BarredPermutation

theorem NRR.BarredPermutation.sameBlock_relabel
    (σ : Equiv.Perm (Fin p)) (c : BarredPermutation p) (i j : Fin p) :
    (c.relabel σ).SameBlock i j ↔
      c.SameBlock (σ.symm i) (σ.symm j) := by sorry
