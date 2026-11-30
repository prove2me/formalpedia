-- Prove2me | Theorems.hex_14.hex_4e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_tup_1
-- name    : ReciprocityTheory.ChartRestriction.G.Geo.Tor.tup_1
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T07:45:05.747057+00:00
-- url     : https://prove2.me/theorems/144efa24-37cc-45ae-9ab6-447f0ab4bc38
-- title:
--   Tor: tup 1
-- statement:
--   The Tor construction uses the tup 1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/BirationalGeometry/ToroidalCompactification/CubicalLawRight.lean#L18-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/BirationalGeometry/ToroidalCompactification/CubicalLawRight.lean#L18-L19

import Definitions.hex_58.hex_10.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_VtUniq
import Definitions.hex_a8.hex_6c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubicalLawRight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
variable {S : Scheme.{0}} {A : Over S} [GrpObj A]
omit [GrpObj A]
attribute [local semireducible] cubG cubφ cubε

theorem ReciprocityTheory.ChartRestriction.G.Geo.Tor.tup_1 {T : Over S} (x x' y : T ⟶ A) : tup x x' y ≫ powPr A (1 : Fin 3) = x' := by sorry
