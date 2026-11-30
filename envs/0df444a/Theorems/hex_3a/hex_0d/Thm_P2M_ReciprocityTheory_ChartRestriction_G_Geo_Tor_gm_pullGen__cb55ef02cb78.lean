-- Prove2me | Theorems.hex_3a.hex_0d.Thm_P2M_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_pullGen__cb55ef02cb78
-- name    : P2M_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_pullGen__cb55ef02cb78
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T08:08:10.099056+00:00
-- url     : https://prove2.me/theorems/3a0dd2fd-6444-4468-beb9-62309443fa7e
-- title:
--   P2 M Reciprocity Theory Chart Restriction G Geo Tor gm pull Gen  cb55ef02cb78: P2 M Reciprocity Theory Chart Restriction G Geo Tor gm pull Gen  cb55ef02cb78
-- statement:
--   The P2 M Reciprocity Theory Chart Restriction G Geo Tor gm pull Gen  cb55ef02cb78 construction uses the P2 M Reciprocity Theory Chart Restriction G Geo Tor gm pull Gen  cb55ef02cb78 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/BirationalGeometry/ToroidalCompactification/ToStkAInjective.lean#L155-L162
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/BirationalGeometry/ToroidalCompactification/ToStkAInjective.lean#L155-L162

import Definitions.hex_0f.hex_a9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsIsoPairOfEq
import Definitions.hex_5d.hex_4a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ToStkAInjective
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
open ReciprocityTheory.ChartRestriction.G.Semi
open scoped CategoryTheory.Obj
variable {X X' Y Y' Y'' : Scheme.{0}}

theorem P2M_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_pullGen__cb55ef02cb78 (L : LB X) {K : Type} [Fintype K] (φ : K → (Y ⟶ X)) (ε : K → ℤ) (t : LB.Gen (LB.LinComb L φ ε))
    {Z Z' : Scheme.{0}} (h : Z ⟶ Y) (r : Z' ⟶ Z) (z : Z') (j : K → L.ι) :
    gm r z (LB.wchart L (fun k => h ≫ φ k) j) ((LB.pullGen L φ ε t h).s j) = gm (r ≫ h) z (LB.wchart L φ j) (t.s j) := by sorry

alias «ReciprocityTheory».«ChartRestriction».«G».«Geo».«Tor».«gm_pullGen'» := P2M_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_pullGen__cb55ef02cb78
