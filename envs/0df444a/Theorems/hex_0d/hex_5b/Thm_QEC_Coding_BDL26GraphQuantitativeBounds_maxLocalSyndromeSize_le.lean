-- Prove2me | Theorems.hex_0d.hex_5b.Thm_QEC_Coding_BDL26GraphQuantitativeBounds_maxLocalSyndromeSize_le
-- name    : QEC.Coding.BDL26GraphQuantitativeBounds.maxLocalSyndromeSize_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-10T03:18:29.907412+00:00
-- url     : https://prove2.me/theorems/0d5bbb95-c515-443f-a1b4-7de16b7c9fff
-- title:
--   BDL26 Graph Quantitative Bounds: max Local Syndrome Size le
-- statement:
--   The measured maximum is bounded by the exported budget, not equated to it.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/GraphQuantitativeBounds.lean#L655-L665
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/GraphQuantitativeBounds.lean#L655-L665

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
open BDL26ReplacementSupport

theorem QEC.Coding.BDL26GraphQuantitativeBounds.maxLocalSyndromeSize_le (P : TannerSquarePresentation)
    (A : TannerSquareAdmissible P) (h : BoundedValence P) (S : OddScale) :
    maxLocalSyndromeSize P S ≤ localCoordinateBound S := by sorry
