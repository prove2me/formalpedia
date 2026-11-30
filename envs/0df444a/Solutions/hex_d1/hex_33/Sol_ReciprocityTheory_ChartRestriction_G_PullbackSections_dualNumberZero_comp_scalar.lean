-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.PullbackSections.dualNumberZero_comp_scalar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T14:53:57.749162+00:00
-- url     : https://prove2.me/submissions/ef9c2fe7-f5b7-486c-bcbb-94629d8c0f73

import Definitions.hex_3d.hex_42.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_BcField
import Definitions.hex_9f.hex_1a.Def_Formalism_LocalToGlobal_ProjectiveLattices_FrameProofs
import Definitions.hex_d7.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_WtFieldPfA
import Theorems.hex_64.hex_90.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_wtfA_fst_epsMul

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
variable {S : Type} [CommRing S] (x : Sp S ⟶ Xo.X)
namespace ReciprocityTheory.ChartRestriction.G.PullbackSections
theorem _root_.solution (a : S) : dualNumberZeroSection x ≫ wtfA_sO x a = dualNumberZeroSection x := by
  apply Over.OverMorphism.ext
  show spMap (TrivSqZeroExt.fstHom S S S).toRingHom ≫ spMap (epsMul a) =
    spMap (TrivSqZeroExt.fstHom S S S).toRingHom
  rw [spMap_comp_spMap, wtfA_fst_epsMul]
end ReciprocityTheory.ChartRestriction.G.PullbackSections
