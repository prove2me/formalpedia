-- Prove2me | Theorems.hex_27.hex_f8.Thm_QEC_Coding_BDL26RXActiveErrorTransport_mem_activeX_iff
-- name    : QEC.Coding.BDL26RXActiveErrorTransport.mem_activeX_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-10T13:24:30.437235+00:00
-- url     : https://prove2.me/theorems/27f89629-c218-4358-9e7d-862a89537acc
-- title:
--   BDL26 RXActive Error Transport: mem active X iff
-- statement:
--   The BDL26 RXActive Error Transport construction uses the mem active X iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/RXActiveErrorTransport.lean#L52-L59
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/RXActiveErrorTransport.lean#L52-L59

import Definitions.hex_69.hex_bf.Def_QEC_Coding_FiniteAlternatingConstruction_RXFiniteBlockTransport
import Definitions.hex_16.hex_64.Def_QEC_Coding_FiniteAlternatingConstruction_GraphQuantitativeBounds
import Definitions.hex_dd.hex_85.Def_QEC_Coding_FiniteAlternatingConstruction_RXActiveErrorTransport
set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.BDL26RXActiveErrorTransport
open BDL26FiniteTannerSquare BDL26TannerLocalRegularity BDL26DecodingGraph
open BDL26IndexedDecoder BDL26RXDecoderAdapter BDL26RXErrorPullback
open BDL26RZMap1CoordinateBridge BDL26RXXStarTransport MultiscaleDecoder RXCoarseGraining
open RXCoarseGraining.RXCoarseGrainingData
open BDL26BoundedValence BDL26GraphQuantitativeBounds
open scoped BigOperators
variable (S : OddScale) (depth : Nat) (i : StepIndex depth) (h : i.val % 2=0)

theorem QEC.Coding.BDL26RXActiveErrorTransport.mem_activeX_iff (E : Upper S depth i) (x : XCoord S i) :
    x ∈ activeX S depth i h E ↔ ∃ p ∈ (rxLx S depth i h).correctionRegion x, E p≠0 := by sorry
