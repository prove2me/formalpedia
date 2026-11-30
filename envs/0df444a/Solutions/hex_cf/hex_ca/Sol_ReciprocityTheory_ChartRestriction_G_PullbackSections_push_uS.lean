-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.PullbackSections.push_uS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T21:34:54.023476+00:00
-- url     : https://prove2.me/submissions/97906257-dbd9-444d-96ff-0109ccfd504f

import Definitions.hex_62.hex_23.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_LieBridgeG
import Definitions.hex_11.hex_d9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_PushRProdPtsResP
import Definitions.hex_d4.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_LieBridgeH
import Theorems.hex_98.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_push_surj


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
open ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l} {S : Type} [CommRing S] [Algebra c.F S]
namespace ReciprocityTheory.ChartRestriction.G.PullbackSections
theorem _root_.solution (y : FrPt Xo c S) (i : Fin (Fintype.card (IxB Dw))) :
    pushHom (hS y.x) (epsR S) (uS y i) = tv (fullB y (eB Dw i)) :=
  (push_surj (hS y.x) (tv (fullB y (eB Dw i)))).choose_spec
end ReciprocityTheory.ChartRestriction.G.PullbackSections
