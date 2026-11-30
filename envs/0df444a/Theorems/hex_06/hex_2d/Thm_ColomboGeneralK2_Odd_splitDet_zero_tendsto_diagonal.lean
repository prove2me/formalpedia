-- Prove2me | Theorems.hex_06.hex_2d.Thm_ColomboGeneralK2_Odd_splitDet_zero_tendsto_diagonal
-- name    : ColomboGeneralK2.Odd.splitDet_zero_tendsto_diagonal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:28:01.115567+00:00
-- url     : https://prove2.me/theorems/062d3b9b-7e7a-55bc-90c3-3cd83d580ccf
-- title:
--   Odd: split Det zero tendsto diagonal
-- statement:
--   At exponent zero, shifting the right knots outwards converges to the
--   diagonal split matrix from the right.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddPairedSplitLimit.lean#L34-L84
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddPairedSplitLimit.lean#L34-L84

import Definitions.hex_3a.hex_03.Def_ColomboGeneralK2_OddMVP1Signatures
import Definitions.hex_af.hex_a8.Def_ColomboGeneralK2_OddPairedSplitLimit
set_option autoImplicit true
open ColomboGeneralK2 ColomboGeneralK2.Odd
open Filter
open scoped BigOperators Topology
noncomputable section

theorem ColomboGeneralK2.Odd.splitDet_zero_tendsto_diagonal {m : Nat} (x : Fin (2 * m) → Real)
    (t : Fin m → Real) :
    Tendsto
      (fun ε : Real => splitDet 0 x t (fun q => t q + ε))
      (𝓝[>] 0) (𝓝 (splitDet 0 x t t)) := by sorry
