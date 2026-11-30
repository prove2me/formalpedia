-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.PullbackSections.wtfA_comb_eig
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T14:48:58.456735+00:00
-- url     : https://prove2.me/submissions/8b062556-95ed-4266-9f81-43aedc8e45ee

import Definitions.hex_3d.hex_42.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_BcField
import Definitions.hex_9f.hex_1a.Def_Formalism_LocalToGlobal_ProjectiveLattices_FrameProofs
import Definitions.hex_d7.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_WtFieldPfA
import Theorems.hex_5e.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_wtfA_pre_prod
import Theorems.hex_50.hex_a6.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_wtfA_sO_comp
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
variable (c : Coeff l)
namespace ReciprocityTheory.ChartRestriction.G.PullbackSections
theorem _root_.solution [Algebra c.F S] (τ : E →+* ℂ) {m : ℕ} (V : Fin m → (tEps x ⟶ Xo.univ.t.G))
    (hV : ∀ j, IsEigAt c τ (V j).left) (a : Fin m → S) : IsEigAt c τ (wtfA_comb x V a).left := by
  intro a'
  haveI := Xo.univ.t.act.hom a'
  have hV' : ∀ j, V j ≫ Xo.univ.t.act.act a' =
      wtfA_sO x (algebraMap c.F S (embK c τ a')) ≫ V j :=
    fun j => Over.OverMorphism.ext (hV j a')
  have key : wtfA_comb x V a ≫ Xo.univ.t.act.act a' =
      wtfA_sO x (algebraMap c.F S (embK c τ a')) ≫ wtfA_comb x V a := by
    unfold wtfA_comb
    rw [wtfA_pre_prod, show (∏ j, wtfA_sO x (a j) ≫ V j) ≫ Xo.univ.t.act.act a' =
        ∏ j, (wtfA_sO x (a j) ≫ V j) ≫ Xo.univ.t.act.act a' from
      map_prod (wtfA_post (Xo.univ.t.act.act a')) _ _]
    refine Finset.prod_congr rfl fun j _ => ?_
    show (wtfA_sO x (a j) ≫ V j) ≫ Xo.univ.t.act.act a' = _
    rw [Category.assoc, hV', ← Category.assoc, ← Category.assoc, wtfA_sO_comp, wtfA_sO_comp,
      mul_comm]
  exact congrArg CommaMorphism.left key
end ReciprocityTheory.ChartRestriction.G.PullbackSections
