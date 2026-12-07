-- Prove2me | Theorems.hex_48.hex_80.Thm_GlobalTheory_potentialGoodReduction_of_neronOggShafarevich
-- name    : GlobalTheory.potentialGoodReduction_of_neronOggShafarevich
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T10:59:45.580634+00:00
-- url     : https://prove2.me/theorems/48803a3b-4fee-549e-ac12-d58902b9575d
-- title:
--   Global Theory: potential Good Reduction of neron Ogg Shafarevich
-- statement:
--   The Global Theory construction uses the potential Good Reduction of neron Ogg Shafarevich property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PotentialGoodReductionOfNeronOggShafarevich.lean#L12-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PotentialGoodReductionOfNeronOggShafarevich.lean#L12-L15

import Mathlib
import Definitions.hex_0d.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteImageInertiaOfPotentialGoodReductionStatement
import Definitions.hex_ce.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasPotentialGoodReductionOfFiniteImageInertiaStatement
import Definitions.hex_6c.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PotentialGoodReductionOfNeronOggShafarevich
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj Pointwise
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.HTLat GlobalTheory.Published GlobalTheory.Published.AbVarRed IsLocalRing
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory

theorem GlobalTheory.potentialGoodReduction_of_neronOggShafarevich :
    GlobalTheory.Published.NeronOggShafarevichSt → GlobalTheory.Published.PotentialGoodReductionSt := by sorry
