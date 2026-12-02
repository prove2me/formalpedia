-- Prove2me | Theorems.hex_0a.hex_6a.Thm_SquareMaximality_Dual_squareScanMultiplierUpperBound_of_window
-- name    : SquareMaximality.Dual.squareScanMultiplierUpperBound_of_window
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T15:15:10.058205+00:00
-- url     : https://prove2.me/theorems/0a6aca2c-db44-5ce3-9498-a9c67ef3e7ec
-- title:
--   Dual: square Scan Multiplier Upper Bound of window
-- statement:
--   A fixed canonical half-plane window bounds every translated scan
--   multiplier from above.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/TappRayleigh.lean#L176-L254
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/TappRayleigh.lean#L176-L254

import Definitions.hex_40.hex_3c.Def_SquareMaximality_Dual_TappWindowScan
import Definitions.hex_5b.hex_f0.Def_SquareMaximality_Dual_TappPrefixBounds
import Definitions.hex_e1.hex_91.Def_SquareMaximality_Inputs_MatrixTreeBridge
import Definitions.hex_b8.hex_b7.Def_SquareMaximality_Dual_TappRayleigh
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Dual
noncomputable section

theorem SquareMaximality.Dual.squareScanMultiplierUpperBound_of_window
    (hMatrixTree : LabeledMultigraphCofactorInput.{0, 0})
    (z : Boundary.LatticePoint) (X Y : ℕ)
    (hx : z.1 + 1 < X) (hy : z.2 + 1 < Y) :
    SquareScanMultiplierUpperBound z X Y hx hy
      (2 + twoForestResistance (halfPlaneWindowGraph z X Y)
        (halfPlaneWindowSW z X Y (by omega) (by omega))
        (halfPlaneWindowNE z X Y hx hy)) := by sorry
