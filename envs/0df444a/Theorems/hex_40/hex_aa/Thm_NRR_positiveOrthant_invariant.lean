-- Prove2me | Theorems.hex_40.hex_aa.Thm_NRR_positiveOrthant_invariant
-- name    : NRR.positiveOrthant_invariant
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:28:50.111886+00:00
-- url     : https://prove2.me/theorems/40aacc45-22c0-5a5b-b95a-91a545738076
-- title:
--   NRR: positive Orthant invariant
-- statement:
--   The NRR construction uses the positive Orthant invariant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimeModel/BoundaryOrthants.lean#L43-L46
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimeModel/BoundaryOrthants.lean#L43-L46

import Definitions.hex_a1.hex_1c.Def_NRR_PrimeModel_ChildTestMap
import Definitions.hex_09.hex_04.Def_NRR_PrimeModel_BoundaryOrthants
set_option autoImplicit true
open NRR
open Geometry
variable {p : ℕ}

theorem NRR.positiveOrthant_invariant (hp : Nat.Prime p) :
    IsPrimeInvariant (hp := hp) (positiveOrthant p) := by sorry
