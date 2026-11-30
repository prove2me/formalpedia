-- Prove2me | solution 1 for PositivityTheory.UnitarySelfGeneration.tw_ok
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T13:50:36.604385+00:00
-- url     : https://prove2.me/submissions/b6b08c43-871c-48df-8656-f03f7eed1d2d

import Definitions.hex_37.hex_50.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_AdelicGroupAlgebraActionInjective
import Definitions.hex_4a.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_PushInvertible
import Definitions.hex_67.hex_19.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_TwMb
import Definitions.hex_ff.hex_17.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_TwSub
import Definitions.hex_11.hex_42.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_TwTate
import Definitions.hex_c2.hex_8b.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_TwDet
import Definitions.hex_c1.hex_91.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_TwOk
import Theorems.hex_b5.hex_66.Thm_PositivityTheory_UnitarySelfGeneration_tw_det
import Theorems.hex_db.hex_e9.Thm_PositivityTheory_UnitarySelfGeneration_tw_mb
import Theorems.hex_9e.hex_1c.Thm_PositivityTheory_UnitarySelfGeneration_tw_sub
import Theorems.hex_71.hex_41.Thm_PositivityTheory_UnitarySelfGeneration_tw_tate


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar
open PositivityTheory PositivityTheory.UnitarySelfGeneration
namespace PositivityTheory.UnitarySelfGeneration
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Level H) (B : Type) [CommRing B] (b : Base l B) (S : Scheme.{0}) (s : S ⟶ Sp B) (o : Obj D l b s) (g : HostAut H) (a : TwIso D g), TwOK o g a := by
  intro E _ _ _ H D l B _ b S s o g a
  obtain ⟨hm1, hm2⟩ := tw_mb E H l g
  refine ⟨fun x hx => o.eta_ker _ (tw_sub _ g.s D.La (a.a l.M) l.Mb hm1.le x hx), fun k _ _ x β hx => ?_⟩
  obtain ⟨hd, I, h1, h2, h3⟩ := o.geom k x β hx
  obtain ⟨J, hJ1, hJ2⟩ := tw_tate E H D g a k _ _ _ I
  refine ⟨tw_det E H D g S _ _ k x _ hd, J, by rw [hJ1]; exact h1, fun y => ?_, fun y hy => ?_⟩
  · rw [hJ2]
    exact h2 _
  · rw [hJ2]
    exact h3 _ (tw_sub _ g.s D.La (a.a l.M) _ hm2.le y hy)
end PositivityTheory.UnitarySelfGeneration
