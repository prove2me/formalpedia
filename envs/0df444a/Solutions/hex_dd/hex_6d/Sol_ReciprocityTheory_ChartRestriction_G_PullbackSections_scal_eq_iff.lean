-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.PullbackSections.scal_eq_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-30T16:19:00.328567+00:00
-- url     : https://prove2.me/submissions/0914cfd3-5e02-47bc-b989-c19cdbc0c16a

import Definitions.hex_bc.hex_d3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_GenBridgeA
import Definitions.hex_3d.hex_42.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_BcField
import Definitions.hex_92.hex_f0.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_GenBridge
import Theorems.hex_d1.hex_69.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_gs_scal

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
theorem _root_.solution (s t : LB.Sec (PPx x)) (a : S) :
    (∀ i, s.f i = scal x a i * t.f i) ↔ ∀ i, ∀ y ∈ (PPx x).U i,
      gs (𝟙 _) y _ (s.f i) = cst (fst (Over.mk x) Xo.univ.t.G).left y a * gs (𝟙 _) y _ (t.f i) := by
  constructor
  · intro h i y hy
    rw [h i, gs_mul (𝟙 _) y _ hy, gs_scal x a i (𝟙 _) y hy, Category.id_comp]
  · intro h i
    apply fn_ext
    intro y hy
    rw [gs_mul (𝟙 _) y _ hy, gs_scal x a i (𝟙 _) y hy, Category.id_comp]
    exact h i y hy
end ReciprocityTheory.ChartRestriction.G.PullbackSections
