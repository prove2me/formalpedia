-- Prove2me | Theorems.hex_37.hex_df.Thm_QEC_Coding_BDL26LevelTwoLocalBranchEndpoint_edge_parity_self
-- name    : QEC.Coding.BDL26LevelTwoLocalBranchEndpoint.edge_parity_self
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-19T05:50:47.052426+00:00
-- url     : https://prove2.me/theorems/37dffec9-7321-490f-9fba-d423af423808
-- title:
--   BDL26 Level Two Local Branch Endpoint: edge parity self
-- statement:
--   Exact coefficient, without assuming equal endpoints or uniform neighbour bits.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/LevelTwoLocalBranchEndpoint.lean#L295-L307
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/LevelTwoLocalBranchEndpoint.lean#L295-L307

import Definitions.hex_6d.hex_0b.Def_QEC_Coding_FiniteAlternatingConstruction_LevelTwoDecoderZero
import Definitions.hex_3b.hex_c7.Def_QEC_Coding_FiniteAlternatingConstruction_RZPhysicalXStarTransport
import Definitions.hex_87.hex_b5.Def_QEC_Coding_FiniteAlternatingConstruction_LevelTwoLocalBranchEndpoint
set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.BDL26LevelTwoLocalBranchEndpoint
open BDL26FiniteTannerSquare BDL26TannerLocalRegularity BDL26DecodingGraph
open BDL26RXLocalReplacement BDL26RZLocalReplacement BDL26LevelTwoCode
open BDL26LevelTwoDistance BDL26RZMap1CoordinateBridge BDL26ReplacementCochainMaps
open scoped BigOperators
open scoped Classical

theorem QEC.Coding.BDL26LevelTwoLocalBranchEndpoint.edge_parity_self (S : OddScale) (q : (P S).Q)
    (e : QDoubleCylinderEdge (transposePresentation (P S)) q S) (h : Error S)
    (hh : supported S (.inl (.inr ⟨q,e⟩)) h) :
    parity S h q=
      h (.inr ⟨q,qDoubleCylinderEdgeStart (transposePresentation (P S)) q S e⟩)+
      h (.inr ⟨q,qDoubleCylinderEdgeEnd (transposePresentation (P S)) q S e⟩) := by sorry
