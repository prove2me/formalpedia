-- Prove2me | Theorems.hex_35.hex_51.Thm_NRR_FoxNeuwirth_cellularObstruction_reference_ne_zero
-- name    : NRR.FoxNeuwirth.cellularObstruction_reference_ne_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:33:41.086388+00:00
-- url     : https://prove2.me/theorems/35517fdf-d6ec-5d2c-97e9-b11c76f590d3
-- title:
--   Fox Neuwirth: cellular Obstruction reference ne zero
-- statement:
--   The Fox Neuwirth construction uses the cellular Obstruction reference ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/CellularCycle.lean#L80-L83
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/CellularCycle.lean#L80-L83

import Definitions.hex_39.hex_39.Def_NRR_PrimePolyhedron_FoxNeuwirth_ModPOrbitCycle
import Definitions.hex_7e.hex_37.Def_NRR_PrimePolyhedron_FoxNeuwirth_ReferenceZero
import Definitions.hex_ff.hex_48.Def_NRR_PrimePolyhedron_FoxNeuwirth_CellularCycle
set_option autoImplicit true
open NRR
variable {p : Nat}
open NRR.FoxNeuwirth

theorem NRR.FoxNeuwirth.cellularObstruction_reference_ne_zero
    (hp : Nat.Prime p) :
    (cellularObstruction hp).referenceCount ≠ 0 := by sorry
