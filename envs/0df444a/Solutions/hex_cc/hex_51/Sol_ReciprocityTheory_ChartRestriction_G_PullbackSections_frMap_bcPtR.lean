-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.PullbackSections.frMap_bcPtR
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T14:35:42.976863+00:00
-- url     : https://prove2.me/submissions/1af3e739-9c1e-4ec3-8306-accf879cfa01

import Definitions.hex_e0.hex_db.Def_Formalism_LocalToGlobal_ProjectiveLattices_ReadProofs
import Definitions.hex_3d.hex_42.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_BcField
import Theorems.hex_d6.hex_b1.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_bcPm_snd
import Theorems.hex_51.hex_46.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_bcPm_fst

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
  {Xo : Moduli Dw l} {c : Coeff l}
variable (Xo c)
variable {Xo c}
namespace ReciprocityTheory.ChartRestriction.G.PullbackSections
theorem _root_.solution (hG : BcGenRSt Xo c) (hL : BcLieRSt Xo c) (p : TRing c.F) {T : Type} [CommRing T]
    [Algebra c.F T] (ψ : p.R →ₐ[c.F] T) (y : FrPt Xo c p.R) : FrMap ψ y (bcPtR hG hL p ψ y) := by
  exact ⟨rfl, fun _ _ => rfl, bcPm ψ.toRingHom y.x, bcPm_snd _ _, bcPm_fst _ _,
    (hG p T ψ y).choose_spec.1⟩
end ReciprocityTheory.ChartRestriction.G.PullbackSections
