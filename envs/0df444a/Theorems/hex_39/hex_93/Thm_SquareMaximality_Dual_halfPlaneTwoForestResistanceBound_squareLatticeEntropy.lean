-- Prove2me | Theorems.hex_39.hex_93.Thm_SquareMaximality_Dual_halfPlaneTwoForestResistanceBound_squareLatticeEntropy
-- name    : SquareMaximality.Dual.halfPlaneTwoForestResistanceBound_squareLatticeEntropy
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T15:15:39.393699+00:00
-- url     : https://prove2.me/theorems/399308d5-4c6c-590e-8868-85e3f36eea8d
-- title:
--   Dual: half Plane Two Forest Resistance Bound square Lattice Entropy
-- statement:
--   End-to-end closure of the half-plane two-forest input used by Tapp's
--   square-family argument.  Matrix--Tree is the sole remaining parameter.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/TappRayleigh.lean#L269-L273
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/TappRayleigh.lean#L269-L273

import Definitions.hex_40.hex_3c.Def_SquareMaximality_Dual_TappWindowScan
import Definitions.hex_5b.hex_f0.Def_SquareMaximality_Dual_TappPrefixBounds
import Definitions.hex_e1.hex_91.Def_SquareMaximality_Inputs_MatrixTreeBridge
import Definitions.hex_b8.hex_b7.Def_SquareMaximality_Dual_TappRayleigh
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Dual
noncomputable section

theorem SquareMaximality.Dual.halfPlaneTwoForestResistanceBound_squareLatticeEntropy
    (hMatrixTree : LabeledMultigraphCofactorInput.{0, 0}) :
    HalfPlaneTwoForestResistanceBound squareLatticeEntropy := by sorry
