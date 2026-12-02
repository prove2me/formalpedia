-- Prove2me | Theorems.hex_21.hex_f6.Thm_SquareMaximality_Dual_not_squareScanMultiplierUpperBound_of_lt_exp_entropy
-- name    : SquareMaximality.Dual.not_squareScanMultiplierUpperBound_of_lt_exp_entropy
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T15:16:04.408154+00:00
-- url     : https://prove2.me/theorems/21f6c890-fc15-5741-a812-eefea7ad8d94
-- title:
--   Dual: not square Scan Multiplier Upper Bound of lt exp entropy
-- statement:
--   Contrapositive form: no uniform scan-current bound can lie strictly
--   below the entropy multiplier.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/TappBulk.lean#L380-L390
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/TappBulk.lean#L380-L390

import Definitions.hex_a4.hex_c9.Def_SquareMaximality_Dual_TappBulkGeometry
import Definitions.hex_52.hex_b1.Def_SquareMaximality_Rectangle_Bulk
import Definitions.hex_9f.hex_60.Def_SquareMaximality_Dual_TappBulk
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Dual
open Filter
open scoped Topology BigOperators
noncomputable section

theorem SquareMaximality.Dual.not_squareScanMultiplierUpperBound_of_lt_exp_entropy
    (hMatrixTree : RectangleCofactorInput)
    (z : Boundary.LatticePoint) {X Y : ℕ}
    (hx : z.1 + 1 < X) (hy : z.2 + 1 < Y) {M : ℝ}
    (hfour : SquarePrefixMultiplierUpperBound 4)
    (hM : M < Real.exp squareLatticeEntropy) :
    ¬SquareScanMultiplierUpperBound z X Y hx hy M := by sorry
