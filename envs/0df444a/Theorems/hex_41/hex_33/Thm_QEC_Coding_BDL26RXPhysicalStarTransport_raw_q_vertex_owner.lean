-- Prove2me | Theorems.hex_41.hex_33.Thm_QEC_Coding_BDL26RXPhysicalStarTransport_raw_q_vertex_owner
-- name    : QEC.Coding.BDL26RXPhysicalStarTransport.raw_q_vertex_owner
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-10T13:33:20.876283+00:00
-- url     : https://prove2.me/theorems/4133efbd-0bab-4d16-86a3-78941516d7a2
-- title:
--   BDL26 RXPhysical Star Transport: raw q vertex owner
-- statement:
--   Glue and retained-face incidences project to the original X-Q incidence.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/RXPhysicalStarTransport.lean#L67-L84
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/RXPhysicalStarTransport.lean#L67-L84

import Definitions.hex_69.hex_bf.Def_QEC_Coding_FiniteAlternatingConstruction_RXFiniteBlockTransport
import Definitions.hex_16.hex_64.Def_QEC_Coding_FiniteAlternatingConstruction_GraphQuantitativeBounds
import Mathlib.Tactic
import Definitions.hex_95.hex_ed.Def_QEC_Coding_FiniteAlternatingConstruction_RXPhysicalStarTransport
set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.BDL26RXPhysicalStarTransport
open BDL26FiniteTannerSquare BDL26TannerLocalRegularity BDL26DecodingGraph
open BDL26IndexedDecoder BDL26RXDecoderAdapter BDL26RXErrorPullback
open BDL26RZMap1CoordinateBridge BDL26RXXStarTransport
open BDL26RXLocalReplacement BDL26ReplacementSupport MultiscaleDecoder
open RXCoarseGraining RXCoarseGraining.RXCoarseGrainingData
open scoped Classical BigOperators

theorem QEC.Coding.BDL26RXPhysicalStarTransport.raw_q_vertex_owner (P : TannerSquarePresentation) (S : OddScale)
    (u : RX0 P S) (q : P.Q) (v : QDoubleCylinderVertex P q S)
    (hu : rxXQIncidence P S u (Sum.inr ⟨q,v⟩)=true) : P.xq u.1 q=true := by sorry
