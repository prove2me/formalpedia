-- Prove2me | solution 1 for GlobalTheory.FlatRow.EigLocal.exists_res
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:12:40.605357+00:00
-- url     : https://prove2.me/submissions/a26bfb33-7c68-422d-b802-2324f45de35b

import Mathlib
import Definitions.hex_9c.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FibreIff
import Definitions.hex_bb.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_HomLieEquivScalarTmul
import Definitions.hex_96.hex_94.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCRing
import Definitions.hex_03.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsLieEigenbasisOfLocalizationsAtPrime
import Theorems.hex_bc.hex_70.Thm_GlobalTheory_FlatRow_EigLocal_scale_dual
import Theorems.hex_6a.hex_3b.Thm_GlobalTheory_FlatRow_EigLocal_isVecOver_mul
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_89.hex_37.Thm_GlobalTheory_FlatLine_ConstSec_ext
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_61.hex_76.Thm_GlobalTheory_FullPoint_IsFibre_ext
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_d1.hex_92.Thm_GlobalTheory_IsVecOver_isTangent
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_6d.hex_be.Thm_GlobalTheory_PsiScalIn_key
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_5d.hex_27.Thm_GlobalTheory_Serre_Lie_hom_smul_left
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_04.hex_4f.Thm_GlobalTheory_ThetaFn_HasAnConst_act
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_8e.hex_36.Thm_GlobalTheory_existsUnique_isVecOver
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.CM GlobalTheory.FlatDegreeCompare Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj GlobalTheory.FlatRow
open GlobalTheory GlobalTheory.FlatRow GlobalTheory.FlatRow.EigLocal
open GlobalTheory.Serre
variable {R R' O : Type} [CommRing R] [CommRing R'] [CommRing O] {f : R →+* R'} {A : Over (Sp R)} {A' : Over (Sp R')}
  [GrpObj A] [GrpObj A'] {φ : A'.left ⟶ A.left}
variable [IsCommMonObj A] [IsCommMonObj A']
namespace GlobalTheory.FlatRow.EigLocal
theorem _root_.solution (h : IsGrpPullback A' A (spMap f) φ) (a : OAct O A) (a' : OAct O A')
    (ha : ∀ x, (a'.act x).left ≫ φ = φ ≫ (a.act x).left) :
    ∃ ρ : Lie a →ₛₗ[f] Lie a', (∀ w, IsVecOver f φ w.hom (ρ w).hom) ∧ ∀ (x : O) w, ρ (x • w) = x • ρ w := by
  choose r hr hu using fun w : Lie a => existsUnique_isVecOver h.1 w.hom
  obtain ⟨ρ, hρ⟩ : ∃ ρ : Lie a → Lie a', ∀ w, (ρ w).hom = r w :=
    ⟨fun w => Lie.mk a' (r w) ((hr w).isTangent h w.isTangent), fun _ => rfl⟩
  have key : ∀ (w : Lie a) (w' : Lie a'), IsVecOver f φ w.hom w'.hom → ρ w = w' := fun w w' e =>
    Lie.ext ((hρ w).trans (hu w _ e).symm)
  replace hr : ∀ w, IsVecOver f φ w.hom (ρ w).hom := fun w => hρ w ▸ hr w
  have h₁ : ∀ v w, ρ (v + w) = ρ v + ρ w := fun v w => key _ _ (by
    rw [Lie.hom_add, Lie.hom_add]; exact isVecOver_mul h (hr v) (hr w))
  have h₂ : ∀ (c : R) w, ρ (c • w) = f c • ρ w := fun c w => key _ _ (by
    have e := hr w
    unfold IsVecOver at e ⊢
    rw [Lie.hom_smul_left, Lie.hom_smul_left]
    exact (Category.assoc _ _ _).trans ((congrArg (spMap (epsScaleR (f c)) ≫ ·) e).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ w.hom.left) (scale_dual f c)).trans (Category.assoc _ _ _)))))
  have h₃ : ∀ (x : O) w, ρ (x • w) = x • ρ w := fun x w => key _ _ (by
    have e := hr w
    unfold IsVecOver at e ⊢
    rw [Lie.hom_act_smul, Lie.hom_act_smul, Over.comp_left, Over.comp_left, Category.assoc, ha, ← Category.assoc, e]
    exact Category.assoc _ _ _)
  exact ⟨⟨⟨ρ, h₁⟩, h₂⟩, hr, h₃⟩
end GlobalTheory.FlatRow.EigLocal
