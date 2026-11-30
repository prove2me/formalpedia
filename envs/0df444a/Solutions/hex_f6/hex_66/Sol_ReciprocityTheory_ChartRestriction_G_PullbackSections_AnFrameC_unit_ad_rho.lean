-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.PullbackSections.AnFrameC.unit_ad_rho
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:52:11.11216+00:00
-- url     : https://prove2.me/submissions/01f0bbd5-0451-4cdb-8d62-35f893dbd493

import Definitions.hex_5b.hex_fc.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_NonemptyUnitAt
import Definitions.hex_7e.hex_13.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_CmHostUnitAddConjEqOne
import Definitions.hex_e3.hex_54.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_AnFrameC
import Theorems.hex_92.hex_14.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_AnFrameC_ad_rho
import Theorems.hex_e5.hex_7f.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_AnFrameC_adj_symm
import Theorems.hex_fc.hex_84.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_AnFrameC_unit_hermForm_act

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.PullbackSections ReciprocityTheory.ChartRestriction.G.PullbackSections.AnFrameC
open AlgebraicGeometry CategoryTheory NumberField ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD
  Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.Pj
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l} {σ : c.F →+* ℂ} {r : ℕ}
namespace ReciprocityTheory.ChartRestriction.G.PullbackSections.AnFrameC
theorem _root_.solution {U : Unf Xo c σ r} {k : U.Comp} {x : (U.X k).dom} {W : UnfAt U k x} (Wu : UnitAt W)
    (a : 𝓞 E) (y z l m : Fin W.g → ℂ) :
    lam2 Wu.Hm (tyAct (tyW W) a y) z (tyAct (tyW W) a l) m =
      lam2 Wu.Hm y (tyAct (tyW W) (H.bar a) z) l (tyAct (tyW W) (H.bar a) m) :=
  ad_rho Wu.Hm _ _ (unit_hermForm_act Wu a)
    (adj_symm Wu.Hm Wu.herm _ _ (unit_hermForm_act Wu a)) y z l m
end ReciprocityTheory.ChartRestriction.G.PullbackSections.AnFrameC
