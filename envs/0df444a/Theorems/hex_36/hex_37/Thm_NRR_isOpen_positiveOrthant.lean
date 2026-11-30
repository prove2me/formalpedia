-- Prove2me | Theorems.hex_36.hex_37.Thm_NRR_isOpen_positiveOrthant
-- name    : NRR.isOpen_positiveOrthant
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:27:54.577277+00:00
-- url     : https://prove2.me/theorems/3637eff0-af6b-5ff2-b9d8-a1bd78278445
-- title:
--   NRR: is Open positive Orthant
-- statement:
--   The NRR construction uses the is Open positive Orthant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimeModel/BoundaryOrthants.lean#L31-L36
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimeModel/BoundaryOrthants.lean#L31-L36

import Definitions.hex_a1.hex_1c.Def_NRR_PrimeModel_ChildTestMap
import Definitions.hex_09.hex_04.Def_NRR_PrimeModel_BoundaryOrthants
set_option autoImplicit true
open NRR
open Geometry
variable {p : ℕ}

theorem NRR.isOpen_positiveOrthant : IsOpen (positiveOrthant p) := by sorry
