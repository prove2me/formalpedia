-- Prove2me | Theorems.hex_42.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_genOf_pow__423ee7
-- name    : ReciprocityTheory.ChartRestriction.G.Geo.Tor.genOf_pow
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T16:13:31.433155+00:00
-- url     : https://prove2.me/theorems/423ee7cf-50b1-54cb-ae58-1c2fd1172760
-- title:
--   Tor: gen Of pow
-- statement:
--   The Tor construction uses the gen Of pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/BirationalGeometry/ToroidalCompactification/ExistsPullSnd.lean#L199-L233
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/BirationalGeometry/ToroidalCompactification/ExistsPullSnd.lean#L199-L233

import Definitions.hex_d9.hex_fa.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_MixCore
import Definitions.hex_a8.hex_6c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubicalLawRight
import Definitions.hex_44.hex_98.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsPullSnd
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
variable {S : Scheme.{0}} {A : Over S} [GrpObj A] [IsCommMonObj A] {L : RigLB A} (c : CubicalStr A L) {T : Over S}
include c

theorem ReciprocityTheory.ChartRestriction.G.Geo.Tor.genOf_pow (hs : L.IsSymmetric) (y : T ⟶ A) (n : ℕ) : GenOf L.L fun _ _ h => h y.left ^ (n ^ 2) * (h (y ^ n).left)⁻¹ := by sorry
