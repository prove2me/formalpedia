-- Prove2me | Theorems.hex_33.hex_27.Thm_QEC_Coding_BDL26LevelTwoOldXStarEndpoint_oldX_parity_support
-- name    : QEC.Coding.BDL26LevelTwoOldXStarEndpoint.oldX_parity_support
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-10T16:50:43.895131+00:00
-- url     : https://prove2.me/theorems/3327d830-004b-4c7d-a15f-a7fd53302bc1
-- title:
--   BDL26 Level Two Old XStar Endpoint: old X parity support
-- statement:
--   Old-X support has no auxiliary Z edges and projects to the full preceding star.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/LevelTwoOldXStarEndpoint.lean#L466-L482
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/LevelTwoOldXStarEndpoint.lean#L466-L482

import Definitions.hex_27.hex_73.Def_QEC_Coding_FiniteAlternatingConstruction_LevelTwoDecoder
import Definitions.hex_3b.hex_c7.Def_QEC_Coding_FiniteAlternatingConstruction_RZPhysicalXStarTransport
import Mathlib.Tactic
import Definitions.hex_c7.hex_b1.Def_QEC_Coding_FiniteAlternatingConstruction_LevelTwoOldXStarEndpoint
set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.BDL26LevelTwoOldXStarEndpoint
open BDL26FiniteAlternatingCore BDL26FiniteTannerSquare BDL26TannerLocalRegularity
open BDL26RXLocalReplacement BDL26RZLocalReplacement BDL26RZMap1CoordinateBridge
open BDL26ReplacementCochainMaps BDL26LevelTwoCode BDL26LevelTwoDistance
open BDL26LevelTwoDecoder BDL26DecodingGraph
open scoped Classical BigOperators
attribute [local instance] QEC.Coding.BDL26LevelTwoOldXStarEndpoint.oldXActualQFintype

theorem QEC.Coding.BDL26LevelTwoOldXStarEndpoint.oldX_parity_support (S : OddScale) (x : (P S).X)
    (c : BDL26FiniteTannerSquare.Two) (h : Word F (C S).Q)
    (hh : hammingSupport h ⊆ BDL26RXPhysicalStarTransport.physicalXStar
      (C S) (Sum.inr (x,c))) :
    ∀ q, rzQParity (P S) S h q≠0 → q∈Neighborhood S x.1 := by sorry
