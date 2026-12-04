-- Prove2me | solution 1 for GlobalTheory.EndConst.acts_of_torusEndOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T09:51:34.647862+00:00
-- url     : https://prove2.me/submissions/21c88e80-c2ad-4c5e-a469-034866086bec

import Mathlib
import Definitions.hex_6f.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UnifPreCharacterGroupIso
import Definitions.hex_91.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ConnectedSpaceThickening
import Definitions.hex_c1.hex_11.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UniformisationEndomorphismCharacterMapConstant
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_25.hex_f1.Thm_GlobalTheory_CharAgree_comp_q_eq_one_iff
import Theorems.hex_f7.hex_86.Thm_GlobalTheory_EndTorus_torusEndOf_iff_appTop
import Theorems.hex_ed.hex_97.Thm_GlobalTheory_SplitTorusHom_appTop_comp
import Theorems.hex_d1.hex_42.Thm_GlobalTheory_TorusCoord_val_torus_point_and_translate
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_76.hex_ce.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_val


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT
open GlobalTheory
open GlobalTheory.EndConst
variable {R : Type} [CommRing R] [IsDomain R] {I : Ideal R} {D : DegPre R} {e : ℕ}
  {G : Over (Spec (CommRingCat.of R))} [GrpObj G] [IsCommMonObj G]
namespace GlobalTheory.EndConst
theorem _root_.solution (g : GtCoord I D e G) (a : thickObj R I e G ⟶ thickObj R I e G)
    {f : D.X → D.X} {t : splitTorus _ D.X ⟶ splitTorus _ D.X} (ht : TorusEndOf D.X f t)
    (hi : g.i ≫ a = t ≫ g.i) : Acts g a.left f := by
  intro Z r z J hJ h x
  let FinalForm : Over (Spec (CommRingCat.of (R ⧸ I ^ (e + 1)))) :=
    Over.mk (r ≫ (thickObj R I e G).hom)
  let b : FinalForm ⟶ thickObj R I e G := Over.homMk r rfl
  let τ := g.isKernel.lift b (toUnit _) ((CharAgree.comp_q_eq_one_iff g b).2 h)
  have hτ : τ ≫ g.i = b := g.isKernel.lift_fst _ _ _
  have hτ' : (τ ≫ t) ≫ g.i = b ≫ a := by rw [Category.assoc, ← hi, ← Category.assoc, hτ]
  have k := (TorusCoord.val_torus_point_and_translate R I D e G g FinalForm (τ ≫ t) 1 z J hJ x).1
  have k' := (TorusCoord.val_torus_point_and_translate R I D e G g FinalForm τ 1 z J hJ (f x)).1
  rw [hτ'] at k
  rw [hτ] at k'
  refine k.trans (Eq.trans (Units.ext ?_) k'.symm)
  rw [gm_val _ _ ⊤ trivial, gm_val _ _ ⊤ trivial]
  refine congrArg (FinalForm.left.presheaf.germ ⊤ z trivial).hom ?_
  exact (SplitTorusHom.appTop_comp τ t _).trans
    (congrArg τ.left.appTop.hom ((EndTorus.torusEndOf_iff_appTop _ _).1 ht x))
end GlobalTheory.EndConst
