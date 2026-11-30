-- Prove2me | Theorems.hex_14.hex_c8.Thm_QEC_Coding_BDL26GraphQuantitativeBounds_rxZeroCell_card_le
-- name    : QEC.Coding.BDL26GraphQuantitativeBounds.rxZeroCell_card_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-10T02:59:59.835227+00:00
-- url     : https://prove2.me/theorems/14c8c9cd-600b-4603-9279-7dc0421c256b
-- title:
--   BDL26 Graph Quantitative Bounds: rx Zero Cell card le
-- statement:
--   The RX local zero-cell envelope is independent of the depth.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/GraphQuantitativeBounds.lean#L337-L348
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/GraphQuantitativeBounds.lean#L337-L348

import Definitions.hex_d4.hex_c3.Def_QEC_Coding_FiniteAlternatingConstruction_QuantitativeBounds
import Definitions.hex_a2.hex_f0.Def_QEC_Coding_FiniteAlternatingConstruction_BoundedValenceSuccessors
import Definitions.hex_cd.hex_d9.Def_QEC_Coding_FiniteAlternatingConstruction_ReplacementSupport
import Definitions.hex_16.hex_64.Def_QEC_Coding_FiniteAlternatingConstruction_GraphQuantitativeBounds
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.BDL26GraphQuantitativeBounds
open BDL26FiniteTannerSquare BDL26TannerLocalRegularity BDL26DecodingGraph
open BDL26QuantitativeBounds BDL26BoundedValence
open BDL26FiniteAlternatingCore BDL26RXLocalReplacement
open scoped BigOperators Classical

theorem QEC.Coding.BDL26GraphQuantitativeBounds.rxZeroCell_card_le (P : TannerSquarePresentation) (A : TannerSquareAdmissible P)
    (h : BoundedValence P) (S : OddScale) (u : Vertex P) :
    Fintype.card (RXZeroCell P S u) ≤ localCoordinateBound S := by sorry
