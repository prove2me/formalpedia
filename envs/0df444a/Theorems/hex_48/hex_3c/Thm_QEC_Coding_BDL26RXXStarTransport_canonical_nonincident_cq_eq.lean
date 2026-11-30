-- Prove2me | Theorems.hex_48.hex_3c.Thm_QEC_Coding_BDL26RXXStarTransport_canonical_nonincident_cq_eq
-- name    : QEC.Coding.BDL26RXXStarTransport.canonical_nonincident_cq_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-10T13:27:14.175857+00:00
-- url     : https://prove2.me/theorems/483c653e-2a1e-45ed-a6f6-35231e6ad88c
-- title:
--   BDL26 RXXStar Transport: canonical nonincident cq eq
-- statement:
--   The BDL26 RXXStar Transport construction uses the canonical nonincident cq eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/RXXStarTransport.lean#L74-L103
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/RXXStarTransport.lean#L74-L103

import Definitions.hex_34.hex_5d.Def_QEC_Coding_FiniteAlternatingConstruction_RXXStarTransport_Geometry
import Definitions.hex_5d.hex_aa.Def_QEC_Coding_FiniteAlternatingConstruction_RXXStarTransport
set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.BDL26RXXStarTransport
open BDL26FiniteTannerSquare BDL26TannerLocalRegularity BDL26DecodingGraph
open BDL26IndexedDecoder BDL26RXDecoderAdapter BDL26RXErrorPullback
open BDL26RZMap1CoordinateBridge MultiscaleDecoder RXCoarseGraining
open RXCoarseGraining.RXCoarseGrainingData
open scoped Classical BigOperators
variable (S : OddScale) (depth : Nat) (i : StepIndex depth) (h : i.val % 2=0)

theorem QEC.Coding.BDL26RXXStarTransport.canonical_nonincident_cq_eq (x : XCoord S i) (q : QCoord S i)
    (hq : q ∉ incidentQ S depth i x) (a b : Upper S depth i)
    (he : OneX S depth i h x a b) :
    cqComponentTotal (rxData S depth i h) (errorSyndrome S depth i a).val q =
      cqComponentTotal (rxData S depth i h) (errorSyndrome S depth i b).val q := by sorry
