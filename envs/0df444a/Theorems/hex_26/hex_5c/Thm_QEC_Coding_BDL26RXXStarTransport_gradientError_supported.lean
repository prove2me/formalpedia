-- Prove2me | Theorems.hex_26.hex_5c.Thm_QEC_Coding_BDL26RXXStarTransport_gradientError_supported
-- name    : QEC.Coding.BDL26RXXStarTransport.gradientError_supported
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-10T06:35:56.960192+00:00
-- url     : https://prove2.me/theorems/265ca9e1-3258-4068-a4f4-f3c7f72f495b
-- title:
--   BDL26 RXXStar Transport: gradient Error supported
-- statement:
--   The BDL26 RXXStar Transport construction uses the gradient Error supported property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/RXXStarTransport/Geometry.lean#L276-L280
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/RXXStarTransport/Geometry.lean#L276-L280

import Definitions.hex_cb.hex_ac.Def_QEC_Coding_FiniteAlternatingConstruction_RXQBlockTransport
import Definitions.hex_34.hex_5d.Def_QEC_Coding_FiniteAlternatingConstruction_RXXStarTransport_Geometry
set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.BDL26RXXStarTransport
open BDL26FiniteTannerSquare BDL26TannerLocalRegularity BDL26DecodingGraph
open BDL26IndexedDecoder BDL26RXDecoderAdapter BDL26RXErrorPullback
open BDL26RZMap1CoordinateBridge MultiscaleDecoder RXCoarseGraining
open RXCoarseGraining.RXCoarseGrainingData
open scoped Classical BigOperators
variable (S : OddScale) (depth : Nat) (i : StepIndex depth) (h : i.val % 2=0)

theorem QEC.Coding.BDL26RXXStarTransport.gradientError_supported (x : XCoord S i) :
    hammingSupport (gradientError S depth i h x) ⊆ (rxLx S depth i h).correctionRegion x := by sorry
