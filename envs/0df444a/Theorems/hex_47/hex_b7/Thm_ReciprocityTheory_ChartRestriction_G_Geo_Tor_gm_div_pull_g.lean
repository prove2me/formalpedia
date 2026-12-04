-- Prove2me | Theorems.hex_47.hex_b7.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_div_pull_g
-- name    : ReciprocityTheory.ChartRestriction.G.Geo.Tor.gm_div_pull_g
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T04:34:22.124137+00:00
-- url     : https://prove2.me/theorems/47b73f71-d44c-4b56-b43e-a318748dfa97
-- title:
--   Tor: gm div pull g
-- statement:
--   The Tor construction uses the gm div pull g property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/BirationalGeometry/ToroidalCompactification/ExtVHom.lean#L46-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/BirationalGeometry/ToroidalCompactification/ExtVHom.lean#L46-L60

import Definitions.hex_17.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExtVPf
import Definitions.hex_ce.hex_b7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_PullCub
import Definitions.hex_59.hex_0e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_PrecompleteBases_PsbLb
import Definitions.hex_7f.hex_c5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExtVHom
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
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G.Semi
variable {X Y : Scheme.{0}}

theorem ReciprocityTheory.ChartRestriction.G.Geo.Tor.gm_div_pull_g {L M : LB X} (f : Y ⟶ X) (y : Y) (J J' : PUnit → M.ι × L.ι)
    (hy : y ∈ ((LB.div M L).pull f).U J ⊓ ((LB.div M L).pull f).U J') :
    gm (𝟙 Y) y _ (((LB.div M L).pull f).g J J') =
      gm f y (M.U (J ⟨⟩).1 ⊓ M.U (J' ⟨⟩).1) (M.g (J ⟨⟩).1 (J' ⟨⟩).1) *
        (gm f y (L.U (J ⟨⟩).2 ⊓ L.U (J' ⟨⟩).2) (L.g (J ⟨⟩).2 (J' ⟨⟩).2))⁻¹ := by sorry
