-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.PullbackSections.frMap_bcPtAny
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-30T16:47:48.729037+00:00
-- url     : https://prove2.me/submissions/de24ad9c-d99e-4335-b5db-8b909dfc737d

import Definitions.hex_ad.hex_cd.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_GenBridgeC
import Definitions.hex_27.hex_af.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_ThValDescIn
import Definitions.hex_5c.hex_16.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_FrBCField
import Theorems.hex_51.hex_46.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_bcPm_fst
import Theorems.hex_d6.hex_b1.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_bcPm_snd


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
variable {Xo : Moduli Dw l} {c : Coeff l}
namespace ReciprocityTheory.ChartRestriction.G.PullbackSections
theorem _root_.solution (hS : ReciprocityTheory.ChartRestriction.G.Out.SecBaseChangeAnySt) (hT : ReciprocityTheory.ChartRestriction.G.Out.SecTwistSt)
    (hL : BcLieAnySt Xo c) {S : Type} [CommRing S] [Algebra c.F S] {K : Type} [Field K] [Algebra c.F K]
    (ψ : S →ₐ[c.F] K) (y : FrPt Xo c S) : FrMap ψ y (bcPtAny hS hT hL ψ y) :=
  ⟨rfl, fun _ _ => rfl, bcPm ψ.toRingHom y.x, bcPm_snd _ _, bcPm_fst _ _, fun _ _ => rfl⟩
end ReciprocityTheory.ChartRestriction.G.PullbackSections
