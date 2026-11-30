-- Prove2me | Theorems.hex_0d.hex_94.Thm_NRR_isOpen_negativeOrthant
-- name    : NRR.isOpen_negativeOrthant
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:27:49.711313+00:00
-- url     : https://prove2.me/theorems/0d945239-54d2-5705-a220-4915a960a26e
-- title:
--   NRR: is Open negative Orthant
-- statement:
--   The NRR construction uses the is Open negative Orthant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimeModel/BoundaryOrthants.lean#L24-L29
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimeModel/BoundaryOrthants.lean#L24-L29

import Definitions.hex_a1.hex_1c.Def_NRR_PrimeModel_ChildTestMap
import Definitions.hex_09.hex_04.Def_NRR_PrimeModel_BoundaryOrthants
set_option autoImplicit true
open NRR
open Geometry
variable {p : ℕ}

theorem NRR.isOpen_negativeOrthant : IsOpen (negativeOrthant p) := by sorry
