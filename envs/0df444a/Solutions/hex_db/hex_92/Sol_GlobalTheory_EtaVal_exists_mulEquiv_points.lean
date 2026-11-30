-- Prove2me | solution 1 for GlobalTheory.EtaVal.exists_mulEquiv_points
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T00:47:30.108488+00:00
-- url     : https://prove2.me/submissions/f789f666-51e6-4ef7-ae89-2377444d5bf0

import Mathlib
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_7b.hex_5e.Def_Development_AbelianVarietyTheory_Definitions_TorusSections_ExistsSecTie
import Definitions.hex_1b.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_TorusSections_IsTorusOf
import Definitions.hex_9a.hex_b5.Def_Formalism_LocalToGlobal_ProjectiveLattices_DataAtPointN3
import Definitions.hex_0d.hex_b6.Def_Formalism_LocalToGlobal_ProjectiveLattices_LiesOverBaseChange
import Definitions.hex_5d.hex_73.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ETPoint
import Definitions.hex_ed.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_FibPointsMulEquiv
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR Formalism.L2.Pj GlobalTheory.EtaForm GlobalTheory.EtaVal
open Formalism.MainNotions.DIV.Cons (SCF intO)
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
open GlobalTheory GlobalTheory.EtaVal
namespace GlobalTheory.EtaVal
theorem _root_.solution {S S' : Scheme.{0}} {G : Over S} {G' : Over S'} [GrpObj G] [GrpObj G']
    {f : S' ⟶ S} {φ : G'.left ⟶ G.left} (h : IsGrpPullback G' G f φ) (T : Over S') :
    ∃ tr : (Over.mk (T.hom ≫ f) ⟶ G) ≃* (T ⟶ G'), (∀ p, (tr p).left ≫ φ = p.left) ∧
      ∀ (a : G ⟶ G) (a' : G' ⟶ G'), a'.left ≫ φ = φ ≫ a.left → ∀ p, tr (p ≫ a) = tr p ≫ a' := by
  have hl : ∀ x : T ⟶ G', (pushHom h T x).left = x.left ≫ φ := fun _ => rfl
  have hinj : ∀ x y : T ⟶ G', x.left ≫ φ = y.left ≫ φ → x = y := fun x y e =>
    Over.OverMorphism.ext (h.1.hom_ext e ((Over.w x).trans (Over.w y).symm))
  have hb : Function.Bijective (pushHom h T) := by
    refine ⟨fun x y e => hinj x y (by rw [← hl, ← hl, e]), fun p => ?_⟩
    refine ⟨Over.homMk (h.1.lift p.left T.hom (Over.w p)) (h.1.lift_snd _ _ _), ?_⟩
    exact Over.OverMorphism.ext ((hl _).trans (h.1.lift_fst _ _ _))
  have key : ∀ p, ((MulEquiv.ofBijective _ hb).symm p).left ≫ φ = p.left := fun p =>
    (hl _).symm.trans (congrArg (fun z => z.left) ((MulEquiv.ofBijective _ hb).apply_symm_apply p))
  refine ⟨(MulEquiv.ofBijective _ hb).symm, key, fun a a' e p => hinj _ _ ?_⟩
  rw [key, Over.comp_left, Over.comp_left, Category.assoc, e, ← Category.assoc, key]
end GlobalTheory.EtaVal
