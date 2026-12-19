-- Prove2me | Theorems.hex_41.hex_b5.Thm_GlobalTheory_HSNef_arithHilbertSamuel_of_ampleHS
-- name    : GlobalTheory.HSNef.arithHilbertSamuel_of_ampleHS
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T10:07:44.977604+00:00
-- url     : https://prove2.me/theorems/41b5a624-2db9-5cf3-b336-3929c4ebdb0c
-- title:
--   HSNef: arith Hilbert Samuel of ample HS
-- statement:
--   The HSNef construction uses the arith Hilbert Samuel of ample HS property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArithHilbertSamuelNefOfAmple.lean#L16-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArithHilbertSamuelNefOfAmple.lean#L16-L26

import Mathlib
import Definitions.hex_2f.hex_a2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SmallFam
import Definitions.hex_10.hex_a2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SmallSecTensTriv_0eb743cfefdcebfb
import Definitions.hex_dd.hex_e0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsAlgClosedBaseChange_f3cff642965d7767
import Definitions.hex_43.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteSmallSecHermitianLineBundleArithVarietyStatement
import Definitions.hex_15.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithHilbertSamuelLowerBoundSemiPosNefOnFibresStatement
import Definitions.hex_14.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithNefVolumeUpperBoundStatement
import Definitions.hex_d4.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithHilbertSamuelNefOfAmple
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.ArInt GlobalTheory.CxPts GlobalTheory.Cartier GlobalTheory.VolBr GlobalTheory.HSNef
set_option autoImplicit false
open GlobalTheory GlobalTheory.HSNef

theorem GlobalTheory.HSNef.arithHilbertSamuel_of_ampleHS :
    GlobalTheory.Published.ArCalc → AmpleHS → SemiPull → GlobalTheory.Published.ArithHilbertSamuel := by sorry
