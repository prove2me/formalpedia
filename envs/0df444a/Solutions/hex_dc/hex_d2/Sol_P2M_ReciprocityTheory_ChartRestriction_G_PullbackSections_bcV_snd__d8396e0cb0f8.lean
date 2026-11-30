-- Prove2me | solution 1 for P2M_ReciprocityTheory_ChartRestriction_G_PullbackSections_bcV_snd__d8396e0cb0f8
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T15:28:26.159132+00:00
-- url     : https://prove2.me/submissions/34764ccb-72d9-4769-89b1-1695712b3ef2

import Definitions.hex_bc.hex_d3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_GenBridgeA
import Definitions.hex_3d.hex_42.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_BcField
import Definitions.hex_92.hex_f0.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_GenBridge
import Theorems.hex_d3.hex_5f.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_gxV_fst
import Theorems.hex_ce.hex_58.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_bcV_fst

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.PullbackSections
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l}
variable {S T : Type} [CommRing S] [CommRing T] (ψ : S →+* T) (x : Sp S ⟶ Xo.X)
namespace ReciprocityTheory.ChartRestriction.G.PullbackSections
theorem _root_.solution : bcV ψ x ≫ pullback.fst _ _ ≫ pullback.fst Xo.univ.t.G.hom x =
    (snd (Over.mk (spMap ψ ≫ x)) Xo.univ.t.G).left := by
  have hbs : bcPm ψ x ≫ (snd (Over.mk x) Xo.univ.t.G).left
      = (snd (Over.mk (spMap ψ ≫ x)) Xo.univ.t.G).left := by
    rw [bcPm, ← Over.comp_left, whiskerRight_snd]
  rw [← Category.assoc, bcV_fst, Category.assoc, gxV_fst, hbs]
end ReciprocityTheory.ChartRestriction.G.PullbackSections
