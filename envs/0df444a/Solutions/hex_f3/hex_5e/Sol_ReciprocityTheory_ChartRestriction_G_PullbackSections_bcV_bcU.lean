-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.PullbackSections.bcV_bcU
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T14:25:42.632798+00:00
-- url     : https://prove2.me/submissions/f9a665ce-e2e3-4ca1-89bf-6dcca0e565c4

import Definitions.hex_bc.hex_d3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_GenBridgeA
import Definitions.hex_3d.hex_42.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_BcField
import Definitions.hex_92.hex_f0.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_GenBridge
import Theorems.hex_40.hex_54.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_gx_ext
import Theorems.hex_ed.hex_4b.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_bcU_fst
import Theorems.hex_0d.hex_28.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_bcU_snd
import Theorems.hex_3f.hex_8b.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_bcV_snd
import Theorems.hex_dc.hex_d2.Thm_P2M_ReciprocityTheory_ChartRestriction_G_PullbackSections_bcV_snd__d8396e0cb0f8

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
theorem _root_.solution : bcV ψ x ≫ bcU ψ x = 𝟙 _ := by
  apply gx_ext (spMap ψ ≫ x)
  · rw [Category.assoc, bcU_fst, bcV_snd, Category.id_comp]
  · rw [Category.assoc, bcU_snd, bcV_snd', Category.id_comp]
end ReciprocityTheory.ChartRestriction.G.PullbackSections
