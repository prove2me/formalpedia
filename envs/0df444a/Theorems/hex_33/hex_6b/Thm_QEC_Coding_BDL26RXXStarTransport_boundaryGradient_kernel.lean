-- Prove2me | Theorems.hex_33.hex_6b.Thm_QEC_Coding_BDL26RXXStarTransport_boundaryGradient_kernel
-- name    : QEC.Coding.BDL26RXXStarTransport.boundaryGradient_kernel
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-10T08:45:05.883756+00:00
-- url     : https://prove2.me/theorems/336bc207-196a-44be-98d6-04024a534080
-- title:
--   BDL26 RXXStar Transport: boundary Gradient kernel
-- statement:
--   The BDL26 RXXStar Transport construction uses the boundary Gradient kernel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/RXXStarTransport/Geometry.lean#L259-L266
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/RXXStarTransport/Geometry.lean#L259-L266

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

theorem QEC.Coding.BDL26RXXStarTransport.boundaryGradient_kernel (x : XCoord S i) :
    (rxContract S depth i h).rx_local_complexes.cxDelta1 x
      (boundaryGradient S depth i h x)=0 := by sorry
