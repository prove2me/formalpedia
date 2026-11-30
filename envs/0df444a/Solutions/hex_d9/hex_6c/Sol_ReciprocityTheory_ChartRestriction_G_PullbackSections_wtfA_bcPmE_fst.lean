-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.PullbackSections.wtfA_bcPmE_fst
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T14:33:43.298342+00:00
-- url     : https://prove2.me/submissions/193e918c-2108-4e1e-94bf-e2256c332da4

import Definitions.hex_3d.hex_42.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_BcField
import Definitions.hex_9f.hex_1a.Def_Formalism_LocalToGlobal_ProjectiveLattices_FrameProofs
import Definitions.hex_d7.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_WtFieldPfA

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
variable {Xo : Moduli Dw l}
variable {S : Type} [CommRing S]
namespace ReciprocityTheory.ChartRestriction.G.PullbackSections
theorem _root_.solution {T : Type} [CommRing T] (ψ : S →+* T) (x : Sp S ⟶ Xo.X) (x' : Sp T ⟶ Xo.X)
    (h : spMap ψ ≫ x = x') :
    wtfA_bcPmE ψ x x' h ≫ (fst (Over.mk x) Xo.univ.t.G).left =
      (fst (Over.mk x') Xo.univ.t.G).left ≫ spMap ψ := by
  unfold wtfA_bcPmE
  rw [← Over.comp_left, whiskerRight_fst, Over.comp_left]
  try rfl
end ReciprocityTheory.ChartRestriction.G.PullbackSections
