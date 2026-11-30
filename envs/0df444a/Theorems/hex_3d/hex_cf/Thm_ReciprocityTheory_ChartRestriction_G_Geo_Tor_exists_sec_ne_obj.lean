-- Prove2me | Theorems.hex_3d.hex_cf.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_sec_ne_obj
-- name    : ReciprocityTheory.ChartRestriction.G.Geo.Tor.exists_sec_ne_obj
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T16:13:30.341884+00:00
-- url     : https://prove2.me/theorems/3dcf8cea-5a3a-54fc-bde9-77ac00bba3e6
-- title:
--   Tor: exists sec ne obj
-- statement:
--   The Tor construction uses the exists sec ne obj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/BirationalGeometry/ToroidalCompactification/ExistsSecNeObj.lean#L251-L274
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/BirationalGeometry/ToroidalCompactification/ExistsSecNeObj.lean#L251-L274

import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_1f.hex_24.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_LawsProved
import Definitions.hex_c0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdExpPf
import Definitions.hex_e8.hex_36.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsSecNeObj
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj TopologicalSpace NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.H1
open scoped CategoryTheory.Obj
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H} {B : Type} [CommRing B]
  {b : Base l B} {X : Scheme.{0}} {s : X ⟶ Sp B}

theorem ReciprocityTheory.ChartRestriction.G.Geo.Tor.exists_sec_ne_obj (hS : SecBaseChangeAnySt) (o : Obj D l b s) {R K : Type} [CommRing R] [IsLocalRing R] [Field K]
    {x : Sp R ⟶ X} {t : SAB H (Sp R)} (m : SABMap t o.t x) (g : R →+* K) {A' : Scheme.{0}} {p' : A' ⟶ Sp K}
    {φ : A' ⟶ t.G.left} (Hp : IsPullback φ p' t.G.hom (spMap g)) :
    ∃ β : LB.Sec t.PP.L, ¬ ∀ y j, φ y ∈ t.PP.L.U j → gs φ y _ (β.f j) = 0 := by sorry
