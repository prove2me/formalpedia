-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.PullbackSections.gxU_gxV
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T16:21:42.58883+00:00
-- url     : https://prove2.me/submissions/a1caaf93-5011-4863-970a-388fb61fca52

import Definitions.hex_bc.hex_d3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_GenBridgeA
import Definitions.hex_3d.hex_42.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_BcField
import Definitions.hex_92.hex_f0.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_GenBridge
import Theorems.hex_6e.hex_7d.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_gxU_fst
import Theorems.hex_6a.hex_0d.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_gxU_snd
import Theorems.hex_d3.hex_5f.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_gxV_fst
import Theorems.hex_92.hex_b5.Thm_Reformulated_AutPerF_Acris_hom_ext
import Theorems.hex_2e.hex_d8.Thm_Reformulated_AutPerF_BdR_hom_ext
import Theorems.hex_f9.hex_59.Thm_Reformulated_AutPerF_Bst_hom_ext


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
variable {S : Type} [CommRing S] (x : Sp S ⟶ Xo.X)
namespace ReciprocityTheory.ChartRestriction.G.PullbackSections
theorem _root_.solution : gxU x ≫ gxV x = 𝟙 _ := by
  apply pullback.hom_ext
  · rw [Category.assoc, gxV_fst, gxU_snd, Category.id_comp]
  · rw [Category.assoc, gxV_snd, gxU_fst, Category.id_comp]
end ReciprocityTheory.ChartRestriction.G.PullbackSections
