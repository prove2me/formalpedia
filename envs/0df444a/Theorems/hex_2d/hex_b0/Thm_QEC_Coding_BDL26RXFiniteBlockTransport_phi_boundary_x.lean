-- Prove2me | Theorems.hex_2d.hex_b0.Thm_QEC_Coding_BDL26RXFiniteBlockTransport_phi_boundary_x
-- name    : QEC.Coding.BDL26RXFiniteBlockTransport.phi_boundary_x
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-10T13:11:27.365514+00:00
-- url     : https://prove2.me/theorems/2db0901c-6f80-4da8-9712-7d04abe63874
-- title:
--   BDL26 RXFinite Block Transport: phi boundary x
-- statement:
--   The BDL26 RXFinite Block Transport construction uses the phi boundary x property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/RXFiniteBlockTransport.lean#L328-L337
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/RXFiniteBlockTransport.lean#L328-L337

import Definitions.hex_5d.hex_aa.Def_QEC_Coding_FiniteAlternatingConstruction_RXXStarTransport
import Definitions.hex_69.hex_bf.Def_QEC_Coding_FiniteAlternatingConstruction_RXFiniteBlockTransport
set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.BDL26RXFiniteBlockTransport
open BDL26FiniteTannerSquare BDL26TannerLocalRegularity BDL26DecodingGraph
open BDL26IndexedDecoder BDL26RXDecoderAdapter BDL26RXErrorPullback
open BDL26RZMap1CoordinateBridge BDL26RXXStarTransport MultiscaleDecoder RXCoarseGraining
open RXCoarseGraining.RXCoarseGrainingData
open scoped Classical BigOperators
variable (S : OddScale) (depth : Nat) (i : StepIndex depth) (h : i.val % 2=0)

theorem QEC.Coding.BDL26RXFiniteBlockTransport.phi_boundary_x (X0 : Finset (XCoord S i)) (x : XCoord S i) (hx : x ∈ X0)
    (a b : Upper S depth i) :
    restrictWordLinear ((rxLx S depth i h).correctionRegion x)
      ((indexedFamily S depth).coboundary0 i.succ (Phi S depth i h X0 a b)) =
      restrictWordLinear ((rxLx S depth i h).correctionRegion x) (updated S depth i h a b) := by sorry
