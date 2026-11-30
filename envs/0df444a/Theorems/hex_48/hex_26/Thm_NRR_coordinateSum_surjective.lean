-- Prove2me | Theorems.hex_48.hex_26.Thm_NRR_coordinateSum_surjective
-- name    : NRR.coordinateSum_surjective
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:06:01.066729+00:00
-- url     : https://prove2.me/theorems/4826cf6a-8504-5700-8eed-6c512a5477ae
-- title:
--   NRR: coordinate Sum surjective
-- statement:
--   Coordinate summation is surjective when there is at least one coordinate.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimeModel/ZeroSumAlgebra.lean#L106-L112
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimeModel/ZeroSumAlgebra.lean#L106-L112

import Definitions.hex_1e.hex_ed.Def_NRR_PrimeModel_PhaseInterfaces
import Definitions.hex_34.hex_d1.Def_NRR_PrimeModel_ZeroSumAlgebra
set_option autoImplicit true
open NRR
open scoped BigOperators
variable {n : ℕ}

theorem NRR.coordinateSum_surjective (hn : 0 < n) :
    Function.Surjective (coordinateSum n) := by sorry
