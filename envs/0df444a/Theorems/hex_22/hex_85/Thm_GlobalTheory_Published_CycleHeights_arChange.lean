-- Prove2me | Theorems.hex_22.hex_85.Thm_GlobalTheory_Published_CycleHeights_arChange
-- name    : GlobalTheory.Published.CycleHeights.arChange
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T09:52:24.673752+00:00
-- url     : https://prove2.me/theorems/2285915c-ef0e-5dd7-b6f5-2f8734128e88
-- title:
--   Cycle Heights: ar Change
-- statement:
--   The Cycle Heights construction uses the ar Change property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/ResidueDegreeOfIsClosedImmersion.lean#L155-L155
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/ResidueDegreeOfIsClosedImmersion.lean#L155-L155

import Mathlib
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_53.hex_08.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__GenericOfIsIsoRestrict_b1b2d6bc2924fe46
import Definitions.hex_85.hex_67.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnderEqGenericPoint
import Definitions.hex_1d.hex_0a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ResidueDegreeOfIsClosedImmersion_506cfde0f956a738
import Theorems.hex_55.hex_ae.Thm_GlobalTheory_Published_ArCalc_arChange

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Set Filter Topology MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.CechPic GlobalTheory.CxPts GlobalTheory.Cartier GlobalTheory.ArInt GlobalTheory.TwistTop
open GlobalTheory GlobalTheory.Published
open GlobalTheory.Published.CycleHeights

theorem GlobalTheory.Published.CycleHeights.arChange (H : CycleHeights) : ArChange := by sorry
