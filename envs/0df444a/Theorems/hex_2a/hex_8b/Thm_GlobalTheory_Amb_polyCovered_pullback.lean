-- Prove2me | Theorems.hex_2a.hex_8b.Thm_GlobalTheory_Amb_polyCovered_pullback
-- name    : GlobalTheory.Amb.polyCovered_pullback
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T13:58:46.461652+00:00
-- url     : https://prove2.me/theorems/2a8b6694-a0d6-52d7-83da-2addea10a17b
-- title:
--   Amb: poly Covered pullback
-- statement:
--   The Amb construction uses the poly Covered pullback property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/ArakelovSingularities/TopologicalKrullDimOfPolyCovered.lean#L21-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/ArakelovSingularities/TopologicalKrullDimOfPolyCovered.lean#L21-L23

import Mathlib
import Definitions.hex_9b.hex_10.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_ArakelovSingularities_PolyDef
import Definitions.hex_93.hex_4a.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_ArakelovSingularities_PolyCons
import Definitions.hex_50.hex_3d.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_ArakelovSingularities_PolyPb
import Definitions.hex_31.hex_9b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsClosedImmersionGenericPoint
import Definitions.hex_62.hex_17.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_ArakelovSingularities_TopologicalKrullDimOfPolyCovered
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9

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
open CategoryTheory AlgebraicGeometry Limits
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Amb
variable {k : Type} [CommRing k]

theorem GlobalTheory.Amb.polyCovered_pullback [IsDomain k] {X Y : Scheme.{0}} (f : X ⟶ Sp k) (g : Y ⟶ Sp k) (a b : ℕ) (hf : PolyCovered f a)
    (hg : PolyCovered g b) : PolyCovered (pullback.fst f g ≫ f) (a + b) := by sorry
