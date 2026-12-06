-- Prove2me | solution 1 for GlobalTheory.ZH.CubeRootAut.hypS_of_invariant
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T22:32:06.169831+00:00
-- url     : https://prove2.me/submissions/26b4eed5-4f15-4b9d-9ba4-4df51b4612a4

import Mathlib
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_17.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_RigGen
import Definitions.hex_d6.hex_71.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_ExistsUniqueEqConstMulEllTheta
import Definitions.hex_f6.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsVariableChangeEisensteinCurve
import Definitions.hex_4e.hex_33.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LocZeroTranslDiffComp
import Definitions.hex_56.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_HypSEisensteinCurve
import Definitions.hex_d4.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ClsLinCombSingle
import Theorems.hex_69.hex_74.Thm_GlobalTheory_CechPic_pull_comp
import Theorems.hex_01.hex_b8.Thm_GlobalTheory_CechPic_pull_id
import Theorems.hex_e1.hex_9c.Thm_GlobalTheory_TripleProd_cls_cubeLB
import Theorems.hex_12.hex_08.Thm_GlobalTheory_TripleProd_pull_cubeCls
import Theorems.hex_cd.hex_8a.Thm_GlobalTheory_ZH_CubeRootAut_cubeCls_pair
import Theorems.hex_b2.hex_f8.Thm_GlobalTheory_ZH_CubeRootAut_cubeCls_triple
import Theorems.hex_9f.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pull_isLB
import Theorems.hex_7e.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_linComb
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH
open Classical
open ReciprocityTheory.ChartRestriction.G.Out
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.CubeRootAut
open GlobalTheory.CechPic GlobalTheory.TripleProd GlobalTheory.WeierstrassCurve GlobalTheory.CMCurve GlobalTheory.AddLaw
variable {S : Scheme.{0}} {G : Over S} [GrpObj G] [IsCommMonObj G]
theorem solution {L : LB G.left} (hL : L.IsLB) (h0 : Rigidified G L)
    (hΘ : ∃ t : LB.Gen (Theta G L), t.IsGen) (w wd : G ⟶ G) [IsMonHom w] [IsMonHom wd]
    (hsum : w * wd = 𝟙 G) (hcomp : wd ≫ w = 𝟙 G) (hw : pull w.left (cls L hL) = cls L hL)
    (hι : pull (ι[G]).left (cls L hL) = cls L hL) : HypS G L := by
  have qw : ∀ {T : Over S} (x : T ⟶ G), pull (x ≫ w).left (cls L hL) = pull x.left (cls L hL) := fun x => by
    rw [Over.comp_left, pull_comp, hw]
  have qwd : ∀ {T : Over S} (x : T ⟶ G), pull (x ≫ wd).left (cls L hL) = pull x.left (cls L hL) := fun x => by
    rw [← qw, Category.assoc, hcomp, Category.comp_id]
  have qι : ∀ {T : Over S} (x : T ⟶ G), pull (x⁻¹).left (cls L hL) = pull x.left (cls L hL) := fun x => by
    rw [Hom.inv_def, Over.comp_left, pull_comp, hι]
  have q1 : ∀ T : Over S, pull (1 : T ⟶ G).left (cls L hL) = 0 := fun T => by
    have e : pull (η[G]).left (cls L hL) = 0 := (cls_eq_zero_iff (pull_isLB hL _)).2 h0
    rw [Hom.one_def, Over.comp_left, pull_comp, e, map_zero]
  have qid : pull (𝟙 G : G ⟶ G).left (cls L hL) = cls L hL := pull_id _
  have hwd : pull wd.left (cls L hL) = cls L hL := by
    have := qwd (𝟙 G)
    rwa [Category.id_comp, qid] at this
  have cube : cubeCls ![𝟙 G, w, w⁻¹] (cls L hL) = 0 := by
    have h : cubeCls (x3 G) (cls L hL) = 0 := (cls_cubeLB _ hL).symm.trans ((cls_eq_zero_iff _).2 hΘ)
    rw [pull_cubeCls (lift (𝟙 G) (lift w w⁻¹)) (x3 G) _ _ (fun i => by fin_cases i <;> simp [x3]), h, map_zero]
  have e₁ : 𝟙 G * w⁻¹ = wd := by rw [← hsum, _root_.mul_comm w wd, mul_inv_cancel_right]
  rw [cubeCls_triple, mul_inv_cancel_right, e₁, mul_inv_cancel, q1, qι, qid, hw, hwd] at cube
  refine ⟨w, wd, inferInstance, inferInstance, hsum, (cls_eq_iff hL (LB.isLB_linComb hL _ _)).1 ?_,
    (cls_eq_iff (LB.isLB_linComb hL _ _) (LB.isLB_linComb hL _ _)).1 ?_⟩
  · refine Eq.trans ?_ (cls_cubeLB _ hL).symm
    rw [cubeCls_pair, q1, qid, hw]
    refine sub_eq_zero.1 (Eq.trans ?_ cube)
    abel
  · refine (cls_cubeLB _ hL).trans (Eq.trans ?_ (cls_cubeLB _ hL).symm)
    have e₂ : (fst G G * (snd G G ≫ wd)) ≫ w = (fst G G ≫ w) * snd G G := by
      rw [MonObj.mul_comp, Category.assoc, hcomp, Category.comp_id]
    rw [cubeCls_pair, cubeCls_pair, ← e₂, qw, qw, qwd]
