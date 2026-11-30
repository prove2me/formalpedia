-- Prove2me | Theorems.hex_38.hex_b6.Thm_NRR_PrimeSymmetry_exists_map_label
-- name    : NRR.PrimeSymmetry.exists_map_label
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:07:21.580779+00:00
-- url     : https://prove2.me/theorems/38b6999d-0b71-5399-b40b-ed9cd469060f
-- title:
--   Prime Symmetry: exists map label
-- statement:
--   The chosen prime symmetry group acts transitively on the labels.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimeModel/PrimeSymmetry.lean#L80-L107
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimeModel/PrimeSymmetry.lean#L80-L107

import Definitions.hex_13.hex_aa.Def_NRR_PrimeModel_CoordinateDecomposition
import Definitions.hex_90.hex_44.Def_NRR_PrimeModel_PrimeSymmetry
set_option autoImplicit true
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unusedVariables false
open NRR
open Equiv
variable {p : ℕ}

theorem NRR.PrimeSymmetry.exists_map_label
    (hp : Nat.Prime p) (i j : Fin p) :
    ∃ g : PrimeSymmetry hp, (PrimeSymmetry.toPerm hp g) i = j := by sorry
