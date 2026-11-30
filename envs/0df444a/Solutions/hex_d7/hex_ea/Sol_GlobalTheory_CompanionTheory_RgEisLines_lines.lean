-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RgEisLines.lines
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T10:48:30.433802+00:00
-- url     : https://prove2.me/submissions/6a322fa6-db0c-4ec8-b8d0-3e1f054aef8a

import Mathlib
import Definitions.hex_f0.hex_c1.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_MirabolicGenerators_SideUnfold
import Definitions.hex_5f.hex_cf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RatVSmul
import Theorems.hex_d8.hex_1a.Thm_GlobalTheory_CompanionTheory_RgEisLines_mulVec_ne_zero
import Theorems.hex_36.hex_ec.Thm_GlobalTheory_CompanionTheory_RgEisLines_single_ne_zero
import Theorems.hex_26.hex_3d.Thm_GlobalTheory_CompanionTheory_RgEisLines_map_mul_inv_mem_stab_iff
import Theorems.hex_ab.hex_90.Thm_GlobalTheory_CompanionTheory_RgEisLines_exists_inv_mulVec_eq
import Theorems.hex_0b.hex_82.Thm_GlobalTheory_CompanionTheory_RgEisLines_algebraMap_injective
import Theorems.hex_92.hex_a4.Thm_GlobalTheory_CompanionTheory_RgEisLines_ratV_smul
import Theorems.hex_2d.hex_52.Thm_GlobalTheory_CompanionTheory_RgEisLines_vec_map
import Theorems.hex_93.hex_70.Thm_GroundTheory_Automorphic_AdelicGLn_diagonal_apply
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_14.hex_cc.Thm_GroundTheory_Automorphic_Reduction_coe_blockOneHom
import Theorems.hex_2d.hex_d9.Thm_GroundTheory_Automorphic_Reduction_coe_diagUnits
import Theorems.hex_74.hex_aa.Thm_GroundTheory_Automorphic_Reduction_finAt_apply
import Theorems.hex_a0.hex_32.Thm_GroundTheory_Automorphic_Reduction_finEval_apply
import Theorems.hex_44.hex_41.Thm_GroundTheory_Automorphic_Reduction_infAt_apply
import Theorems.hex_d1.hex_45.Thm_GroundTheory_Automorphic_Reduction_infEval_apply
import Theorems.hex_a5.hex_26.Thm_GroundTheory_Automorphic_RestrictedProduct_matrixUnitsEquiv_apply
import Theorems.hex_4d.hex_d9.Thm_GroundTheory_Automorphic_coe_iwasawaHomeomorph_apply
import Theorems.hex_44.hex_26.Thm_GroundTheory_Global_HeckeCharacter_coeffTerm_bot
import Theorems.hex_c5.hex_f3.Thm_GroundTheory_Global_HeckeCharacter_toIdele_diagonal
import Theorems.hex_b7.hex_a6.Thm_GroundTheory_Global_IdeleClassGroup_ideleModule_mk
import Theorems.hex_4c.hex_17.Thm_GroundTheory_Global_IdeleGroup_coe_finiteComponent
import Theorems.hex_00.hex_9b.Thm_GroundTheory_Global_IdeleGroup_coe_finiteEmbedding
import Theorems.hex_16.hex_4a.Thm_GroundTheory_Global_IdeleGroup_coe_finiteProj
import Theorems.hex_04.hex_92.Thm_GroundTheory_Global_IdeleGroup_coe_finiteProj_diagonal
import Theorems.hex_4e.hex_63.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteEmbedding
import Theorems.hex_f3.hex_08.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteProj
import Theorems.hex_cb.hex_99.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteProj_diagonal
import Theorems.hex_c7.hex_30.Thm_GroundTheory_Global_IdeleGroup_coe_standardOpenSubgroupEquiv_symm_apply
import Theorems.hex_f7.hex_08.Thm_GroundTheory_Global_IdeleGroup_coe_unitsToUnits
import Theorems.hex_a4.hex_30.Thm_GroundTheory_Global_IdeleGroup_finiteAdeleSingle_apply_self
import Theorems.hex_68.hex_95.Thm_GroundTheory_Global_IdeleGroup_finiteComponent_finiteUnitsSingle
import Theorems.hex_01.hex_52.Thm_GroundTheory_Global_IdeleGroup_finiteProj_finiteEmbedding
import Theorems.hex_32.hex_dd.Thm_GroundTheory_Global_IdeleGroup_finiteProj_infiniteEmbedding
import Theorems.hex_75.hex_53.Thm_GroundTheory_Global_IdeleGroup_finiteUnitsEquiv_apply
import Theorems.hex_7d.hex_23.Thm_GroundTheory_Global_IdeleGroup_infiniteProj_finiteEmbedding
import Theorems.hex_c6.hex_e8.Thm_GroundTheory_Global_IdeleGroup_infiniteProj_infiniteEmbedding
import Theorems.hex_df.hex_db.Thm_GroundTheory_Global_IdeleGroup_prodRestrictedEquiv_apply_fst
import Theorems.hex_13.hex_87.Thm_GroundTheory_Global_IdeleGroup_prodRestrictedEquiv_apply_snd
import Theorems.hex_f4.hex_50.Thm_GroundTheory_Global_IdeleGroup_standardOpenSubgroupEquiv_apply_fst
import Theorems.hex_00.hex_61.Thm_GroundTheory_Global_IdeleGroup_standardOpenSubgroupEquiv_apply_snd
import Theorems.hex_2c.hex_27.Thm_GroundTheory_Global_IdeleGroup_toFinite_ofFinite
import Theorems.hex_be.hex_54.Thm_GroundTheory_Global_IdeleGroup_toInfinite_ofFinite
import Theorems.hex_58.hex_1c.Thm_GroundTheory_Global_RestrictedProduct_continuousUnitsEquiv_apply
import Theorems.hex_f8.hex_84.Thm_GroundTheory_Global_adeleRing_mul_fst
import Theorems.hex_18.hex_00.Thm_GroundTheory_Global_adeleRing_mul_snd
import Theorems.hex_0c.hex_34.Thm_GroundTheory_Global_coe_finiteSingleUnits
import Theorems.hex_17.hex_07.Thm_GroundTheory_Global_coe_integerEquivAdicCompletionIntegers
import Theorems.hex_0d.hex_5b.Thm_GroundTheory_Global_finiteAdeleEval_apply
import Theorems.hex_e2.hex_48.Thm_GroundTheory_Global_finiteAdeleInr_fst
import Theorems.hex_ad.hex_96.Thm_GroundTheory_Global_finiteAdeleInr_snd
import Theorems.hex_05.hex_c8.Thm_GroundTheory_Global_finiteAdeleSingleAdd_apply_self
import Theorems.hex_f4.hex_5f.Thm_GroundTheory_Global_infiniteAdeleInl_fst
import Theorems.hex_d3.hex_d5.Thm_GroundTheory_Global_infiniteAdeleInl_snd
import Theorems.hex_73.hex_db.Thm_GroundTheory_Global_infinitePlaceIncl_snd
import Theorems.hex_62.hex_08.Thm_GroundTheory_Global_residueFieldEquiv_mk
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.AdelicGLn.diagonal_apply
attribute [local simp] GroundTheory.Automorphic.GLnLocal.quotientEquivLattice_mk
attribute [local simp] GroundTheory.Automorphic.Reduction.coe_blockOneHom
attribute [local simp] GroundTheory.Automorphic.Reduction.coe_diagUnits
attribute [local simp] GroundTheory.Automorphic.Reduction.finAt_apply
attribute [local simp] GroundTheory.Automorphic.Reduction.finEval_apply
attribute [local simp] GroundTheory.Automorphic.Reduction.infAt_apply
attribute [local simp] GroundTheory.Automorphic.Reduction.infEval_apply
attribute [local simp] GroundTheory.Automorphic.RestrictedProduct.matrixUnitsEquiv_apply
attribute [local simp] GroundTheory.Automorphic.coe_iwasawaHomeomorph_apply
attribute [local simp] GroundTheory.Global.HeckeCharacter.coeffTerm_bot
attribute [local simp] GroundTheory.Global.HeckeCharacter.toIdele_diagonal
attribute [local simp] GroundTheory.Global.IdeleClassGroup.ideleModule_mk
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteComponent
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteProj
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteProj_diagonal
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteProj
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteProj_diagonal
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_standardOpenSubgroupEquiv_symm_apply
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_unitsToUnits
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteAdeleSingle_apply_self
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteComponent_finiteUnitsSingle
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteProj_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteProj_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteUnitsEquiv_apply
attribute [local simp] GroundTheory.Global.IdeleGroup.infiniteProj_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.infiniteProj_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.prodRestrictedEquiv_apply_fst
attribute [local simp] GroundTheory.Global.IdeleGroup.prodRestrictedEquiv_apply_snd
attribute [local simp] GroundTheory.Global.IdeleGroup.standardOpenSubgroupEquiv_apply_fst
attribute [local simp] GroundTheory.Global.IdeleGroup.standardOpenSubgroupEquiv_apply_snd
attribute [local simp] GroundTheory.Global.IdeleGroup.toFinite_ofFinite
attribute [local simp] GroundTheory.Global.IdeleGroup.toInfinite_ofFinite
attribute [local simp] GroundTheory.Global.RestrictedProduct.continuousUnitsEquiv_apply
attribute [local simp] GroundTheory.Global.adeleRing_mul_fst
attribute [local simp] GroundTheory.Global.adeleRing_mul_snd
attribute [local simp] GroundTheory.Global.coe_finiteSingleUnits
attribute [local simp] GroundTheory.Global.coe_integerEquivAdicCompletionIntegers
attribute [local simp] GroundTheory.Global.finiteAdeleEval_apply
attribute [local simp] GroundTheory.Global.finiteAdeleInr_fst
attribute [local simp] GroundTheory.Global.finiteAdeleInr_snd
attribute [local simp] GroundTheory.Global.finiteAdeleSingleAdd_apply_self
attribute [local simp] GroundTheory.Global.infiniteAdeleInl_fst
attribute [local simp] GroundTheory.Global.infiniteAdeleInl_snd
attribute [local simp] GroundTheory.Global.infinitePlaceIncl_snd
attribute [local simp] GroundTheory.Global.residueFieldEquiv_mk



set_option autoImplicit false
noncomputable section
open Matrix NumberField
open scoped NumberField.AdeleRing
open PositivityTheory.RgEis PositivityTheory.RgEis.MG
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgEisLines
variable {k : Type} [Field k] [NumberField k] {ι : Type} [Fintype ι] [DecidableEq ι]
namespace GlobalTheory.CompanionTheory.RgEisLines
theorem _root_.solution : Lines := by
  intro G _ _ _ _ K _ k _ _ ι _ _ π Γ P i ω d c η hS
  have alg_inj : Function.Injective (algebraMap k 𝔸[k]) := GlobalTheory.CompanionTheory.RgEisLines.algebraMap_injective
  have hpick : ∀ γ : Γ, ∃ B : GL ι k,
      Matrix.GeneralLinearGroup.map (n := ι) (algebraMap k 𝔸[k]) B = π γ := by
    intro γ
    obtain ⟨B, hB⟩ := MonoidHom.mem_range.mp (hS.piΓ γ γ.2)
    exact ⟨B, hB⟩
  choose Bf hBf using hpick
  have hne : ∀ γ : Γ, (((Bf γ)⁻¹ : GL ι k) : Matrix ι ι k) *ᵥ Pi.single i 1 ≠ 0 := fun γ =>
    GlobalTheory.CompanionTheory.RgEisLines.mulVec_ne_zero _ (GlobalTheory.CompanionTheory.RgEisLines.single_ne_zero i)
  let f : Γ → Projectivization k (ι → k) := fun γ => Projectivization.mk k _ (hne γ)
  have key : ∀ γ γ' : Γ, f γ = f γ' ↔ ((γ' : G) * (γ : G)⁻¹) ∈ P := by
    intro γ γ'
    show Projectivization.mk k _ (hne γ) = Projectivization.mk k _ (hne γ') ↔ _
    rw [Projectivization.mk_eq_mk_iff, hS.mem, map_mul, map_inv, ← hBf γ, ← hBf γ', ← map_inv, ← map_mul,
      GlobalTheory.CompanionTheory.RgEisLines.map_mul_inv_mem_stab_iff _ alg_inj]
    simp only [Units.smul_def]
  let F : Cos P Γ → Projectivization k (ι → k) := Quotient.lift f (fun a b h => by
    rw [key]
    have h' := QuotientGroup.rightRel_apply.mp h
    rwa [Subgroup.mem_subgroupOf, Subgroup.coe_mul, Subgroup.coe_inv] at h')
  have hFinj : Function.Injective F := by
    intro q₁ q₂ h
    obtain ⟨γ, rfl⟩ := Quotient.exists_rep q₁
    obtain ⟨γ', rfl⟩ := Quotient.exists_rep q₂
    apply Quotient.sound
    apply QuotientGroup.rightRel_apply.mpr
    rw [Subgroup.mem_subgroupOf, Subgroup.coe_mul, Subgroup.coe_inv]
    exact (key γ γ').1 h
  have hFsurj : Function.Surjective F := by
    intro l
    obtain ⟨g, hg⟩ := GlobalTheory.CompanionTheory.RgEisLines.exists_inv_mulVec_eq (k := k) i l.rep_nonzero
    have hmem : Matrix.GeneralLinearGroup.map (n := ι) (algebraMap k 𝔸[k]) g ∈ (adStd k).ratGL ι :=
      MonoidHom.mem_range.mpr ⟨g, rfl⟩
    obtain ⟨γ, hγ, hst⟩ := hS.trans _ hmem
    have h2 : Matrix.GeneralLinearGroup.map (n := ι) (algebraMap k 𝔸[k]) (g * (Bf ⟨γ, hγ⟩)⁻¹) ∈
        stab 𝔸[k] ({i} : Set ι) := by
      rw [map_mul, map_inv, hBf]
      exact hst
    obtain ⟨b, hb⟩ := (GlobalTheory.CompanionTheory.RgEisLines.map_mul_inv_mem_stab_iff _ alg_inj _ _ i).1 h2
    refine ⟨Quotient.mk _ ⟨γ, hγ⟩, ?_⟩
    refine Eq.trans ?_ (Projectivization.mk_rep l)
    show Projectivization.mk k _ (hne ⟨γ, hγ⟩) = _
    rw [Projectivization.mk_eq_mk_iff]
    exact ⟨b, by rw [Units.smul_def, ← hg]; exact hb⟩
  refine ⟨Equiv.ofBijective F ⟨hFinj, hFsurj⟩, fun q => ?_⟩
  have hq : F q = f (Quotient.out q) := by
    calc F q = F (Quotient.mk _ (Quotient.out q)) := by rw [Quotient.out_eq]
      _ = f (Quotient.out q) := rfl
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep (K := k) _ (hne (Quotient.out q))
  refine ⟨a, ?_⟩
  have e1 : (Equiv.ofBijective F ⟨hFinj, hFsurj⟩ q).rep =
      a • ((((Bf (Quotient.out q))⁻¹ : GL ι k) : Matrix ι ι k) *ᵥ Pi.single i 1) := by
    rw [ha]
    exact congrArg Projectivization.rep hq
  have e2 : MG.vec (π (rep q)) i = ratV ((((Bf (Quotient.out q))⁻¹ : GL ι k) : Matrix ι ι k) *ᵥ Pi.single i 1) := by
    rw [show π (rep q) = Matrix.GeneralLinearGroup.map (n := ι) (algebraMap k 𝔸[k]) (Bf (Quotient.out q)) from
      (hBf (Quotient.out q)).symm, GlobalTheory.CompanionTheory.RgEisLines.vec_map]
  rw [e1, GlobalTheory.CompanionTheory.RgEisLines.ratV_smul, e2]
end GlobalTheory.CompanionTheory.RgEisLines
