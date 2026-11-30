-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.PullbackSections.wtfA_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T14:50:16.110842+00:00
-- url     : https://prove2.me/submissions/2a011e0f-88ac-41bc-a902-f3342a1cc5fe

import Definitions.hex_3d.hex_42.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_BcField
import Definitions.hex_9f.hex_1a.Def_Formalism_LocalToGlobal_ProjectiveLattices_FrameProofs
import Definitions.hex_d7.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_WtFieldPfA
import Theorems.hex_06.hex_6a.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_wtfA_epsMul_zero
import Theorems.hex_ee.hex_90.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_dualNumberZero_comp_tangent
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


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
theorem _root_.solution {V : tEps x ⟶ Xo.univ.t.G} (h : IsTanAt x V.left) : wtfA_sO x 0 ≫ V = 1 := by
  have hq : wtfA_sO x 0 = wtfA_q x ≫ dualNumberZeroSection x := by
    apply Over.OverMorphism.ext
    show spMap (epsMul 0) =
      spMap (algebraMap S (DualNumber S)) ≫ spMap (TrivSqZeroExt.fstHom S S S).toRingHom
    rw [spMap_comp_spMap, wtfA_epsMul_zero]
  rw [hq, Category.assoc, dualNumberZero_comp_tangent x h, MonObj.comp_one]
end ReciprocityTheory.ChartRestriction.G.PullbackSections
