-- Prove2me | Theorems.hex_16.hex_ce.Thm_QEC_Coding_BDL26RXActiveErrorTransport_gradient_pair_restriction_right
-- name    : QEC.Coding.BDL26RXActiveErrorTransport.gradient_pair_restriction_right
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-10T13:52:11.011507+00:00
-- url     : https://prove2.me/theorems/16ced20d-2009-4097-b1c7-c1ae0f1aece7
-- title:
--   BDL26 RXActive Error Transport: gradient pair restriction right
-- statement:
--   The BDL26 RXActive Error Transport construction uses the gradient pair restriction right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/RXActiveErrorTransport.lean#L470-L474
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/RXActiveErrorTransport.lean#L470-L474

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

theorem QEC.Coding.BDL26RXActiveErrorTransport.gradient_pair_restriction_right (x0 x1 : XCoord S i) (hn : x0≠x1) :
    restrictWordLinear ((rxLx S depth i h).correctionRegion x1)
      (gradientError S depth i h x0+gradientError S depth i h x1)=boundaryGradient S depth i h x1 := by sorry
