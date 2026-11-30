-- Prove2me | Theorems.hex_17.hex_71.Thm_GlobalTheory_IsoSpread_spMap_subtype_comp
-- name    : GlobalTheory.IsoSpread.spMap_subtype_comp
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T12:52:12.469565+00:00
-- url     : https://prove2.me/theorems/17715189-7de2-4dbc-8823-8902610ec7e5
-- title:
--   Iso Spread: sp Map subtype comp
-- statement:
--   The Iso Spread construction uses the sp Map subtype comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BaseChangeIsoSpreadsToSubring.lean#L19-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BaseChangeIsoSpreadsToSubring.lean#L19-L22

import Mathlib
import Definitions.hex_67.hex_de.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Clauses
import Definitions.hex_4f.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_MorphismDescendsToSubring
import Definitions.hex_2b.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MorphismsEqSpreadToSubring
import Definitions.hex_9d.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseChangeIsoSpreadsToSubring
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.IsoSpread

theorem GlobalTheory.IsoSpread.spMap_subtype_comp {S : Type} [CommRing S] {A B : Subring S} (h : A ≤ B) :
    spMap B.subtype ≫ spMap (Subring.inclusion h) = spMap A.subtype := by sorry
