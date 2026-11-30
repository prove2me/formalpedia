-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.Geo.Tor.pmaps_pullGen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T08:46:38.362194+00:00
-- url     : https://prove2.me/submissions/c762fccd-5a15-4bd8-9bb2-540363e37a29

import Definitions.hex_0f.hex_a9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsIsoPairOfEq
import Definitions.hex_5d.hex_4a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ToStkAInjective
import Theorems.hex_3a.hex_0d.Thm_P2M_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_pullGen__cb55ef02cb78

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
namespace ReciprocityTheory.ChartRestriction.G.Geo.Tor
theorem _root_.solution {L : LB X} {L' : LB X'} {F : X' ⟶ X} {w : LB.Iso L' (L.pull F)} {K : Type} [Fintype K]
    {φ' : K → (Y' ⟶ X')} {φ : K → (Y ⟶ X)} {ε : K → ℤ} {a : LB.Gen (LB.LinComb L' φ' ε)}
    {t : LB.Gen (LB.LinComb L φ ε)} {h : Y' ⟶ Y} (H : PMaps w φ' φ ε a t h) (v : Y'' ⟶ Y') (v' : Y'' ⟶ Y)
    (hv : v ≫ h = v') :
    PMaps w (fun k => v ≫ φ' k) (fun k => v' ≫ φ k) ε (LB.pullGen L' φ' ε a v) (LB.pullGen L φ ε t v') (𝟙 _) := by
  intro Z r z p q h1 h2
  have e := H Z (r ≫ v) z p q (fun k => by simpa using h1 k) (fun k => by simpa using h2 k)
  simp only [Category.assoc, hv] at e
  simp only [Category.comp_id]
  rw [gm_pullGen', gm_pullGen', e]
end ReciprocityTheory.ChartRestriction.G.Geo.Tor
