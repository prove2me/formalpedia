-- Prove2me | solution 1 for GlobalTheory.ZJ.KerSubgroup.mul_eq_of_univ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T21:36:53.830137+00:00
-- url     : https://prove2.me/submissions/38798a66-ff89-4e78-9110-c8105ce57644

import Mathlib
import Definitions.hex_1e.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsNormalSchemeSp
import Definitions.hex_3c.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsAffineSplitTorusLeft
import Definitions.hex_c5.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_OfTorusBased
import Definitions.hex_63.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsScalMulEqZero
import Definitions.hex_f9.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_PullPullAndSplitPull
import Definitions.hex_52.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TorusCutByInvariantRatiosFieldStatement
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_af.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsMonHomGenericFibreKernelTorus
import Theorems.hex_b7.hex_6f.Thm_GlobalTheory_ZJ_KerSubgroup_rel_pull
import Theorems.hex_4f.hex_3d.Thm_GlobalTheory_ZJ_KerSubgroup_one_left_fst
import Theorems.hex_aa.hex_01.Thm_GlobalTheory_FunDescent_hom_ext
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_92.hex_2d.Thm_P2M_GlobalTheory_exists_baseChange_injective_of_dense__4624a04d1828
import Theorems.hex_84.hex_07.Thm_P2M_GlobalTheory_exists_baseChange_surjective_of_dense__a932f7bbd364
import Theorems.hex_b7.hex_f0.Thm_P2M_GlobalTheory_exists_free_tensor_of_isUnit__5f2cbf569555
import Theorems.hex_64.hex_cf.Thm_P2M_GlobalTheory_exists_pow_smul_mem_range_of_surjective_baseChange__8fa7102229f8
import Theorems.hex_53.hex_30.Thm_P2M_GlobalTheory_generic_freeness__a4725f454720
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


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
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ZJ
noncomputable section
open GlobalTheory GlobalTheory.ZJ GlobalTheory.ZJ.KerSubgroup
open SplitPull
variable {S : Scheme.{0}} {H : Over S} [GrpObj H]
namespace GlobalTheory.ZJ.KerSubgroup
theorem _root_.solution {S' : Scheme.{0}} (t : S' ⟶ S) [IsAffineHom (pullback.fst H.hom t)]
    {C : Charts H.left} {a : {i // C.wt i = C.c₀}} {d : ℕ} {j : Fin d → C.I} {Z : Over S} {k₁ k₂ k₃ : Z ⟶ H}
    (hu : ∀ (Y : Over S) (l₁ l₂ l₃ : Y ⟶ H), Rel C a j l₁.left l₂.left l₃.left (1 : Y ⟶ H).left →
        ∃ z : Y ⟶ Z, z ≫ k₁ = l₁ ∧ z ≫ k₂ = l₂ ∧ z ≫ k₃ = l₃)
    (hgen : (Over.pullback t).map (k₁ * k₂) = (Over.pullback t).map k₃) {Y : Over S'}
    {l₁ l₂ l₃ : Y ⟶ (Over.pullback t).obj H}
    (hl : Rel (C.pull (pullback.fst H.hom t)) a j l₁.left l₂.left l₃.left
      (1 : Y ⟶ (Over.pullback t).obj H).left) : l₁ * l₂ = l₃ := by
  have h := (rel_pull C _ a j _ _ _ _).1 hl
  let Y₀ : Over S := Over.mk (Y.hom ≫ t)
  let P (k : Y ⟶ (Over.pullback t).obj H) : Y₀ ⟶ H :=
    Over.homMk (k.left ≫ pullback.fst H.hom t) (by
      change _ = Y.hom ≫ t
      rw [← Over.w k]
      exact (Category.assoc _ _ _).trans ((congrArg (k.left ≫ ·) pullback.condition).trans
        (Category.assoc _ _ _).symm))
  have e := (one_left_fst (H := H) t Y Y₀ (𝟙 _) (Category.id_comp _)).trans (Category.id_comp _)
  obtain ⟨z, h₁, h₂, h₃⟩ := hu Y₀ (P l₁) (P l₂) (P l₃) (e ▸ h)
  let z' : Y ⟶ (Over.pullback t).obj Z :=
    Over.homMk (pullback.lift z.left Y.hom (Over.w z)) (pullback.lift_snd _ _ _)
  have key : ∀ (k : Z ⟶ H) (l : Y ⟶ (Over.pullback t).obj H), z ≫ k = P l →
      z' ≫ (Over.pullback t).map k = l := by
    intro k l hl
    ext1
    refine pullback.hom_ext ?_ ((Over.w _).trans (Over.w l).symm)
    refine (Category.assoc _ _ _).trans ((congrArg (z'.left ≫ ·) (SplitTorusPoints.map_left_fst t k)).trans
      ((Category.assoc _ _ _).symm.trans ?_))
    exact (congrArg (· ≫ k.left) (pullback.lift_fst _ _ _)).trans (congrArg CommaMorphism.left hl)
  rw [← key _ _ h₃, ← hgen, Functor.map_mul, MonObj.comp_mul, key _ _ h₁, key _ _ h₂]
end GlobalTheory.ZJ.KerSubgroup
