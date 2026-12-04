-- Prove2me | solution 1 for GlobalTheory.ConstBasis.lieMult_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T20:05:53.578958+00:00
-- url     : https://prove2.me/submissions/6b5ee92f-a5f6-4a02-b4f8-1242a3dd548a

import Mathlib
import Definitions.hex_b4.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsFramedPointChangedByLetters
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_e1.hex_5c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_DimSplitPf
import Definitions.hex_f6.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueConstantTangentVectorsAlongArc
import Definitions.hex_1f.hex_28.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_LieImgIffIsLieCombStatement
import Definitions.hex_24.hex_48.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsConstantLieBasisArcGroup
import Definitions.hex_07.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsConstantLieBasisArcGroupStatement
import Definitions.hex_ed.hex_36.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_CommonEigenvectorsFlatBaseChange
import Definitions.hex_e7.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_HomBaseChangeBijectiveOfLeNilradical
import Definitions.hex_bb.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_HomLieEquivScalarTmul
import Definitions.hex_4b.hex_87.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsIsLieBasisBaseChange
import Definitions.hex_8a.hex_36.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsIsLieBasisEigen
import Definitions.hex_a7.hex_22.Def_Development_AbelianVarietyTheory_Proofs_HermitianTraceForms_ExistsIsComplEigenSubOfValuationRing
import Definitions.hex_93.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCompletionPointClosedPointMemOfSmooth
import Definitions.hex_0f.hex_af.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsPullbackPullbackMap
import Definitions.hex_35.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsConstantEigenbasisTangentArc
import Theorems.hex_f9.hex_da.Thm_GlobalTheory_ConstBasis_map_surjective
import Theorems.hex_91.hex_c3.Thm_GlobalTheory_ArcQ_ThMul_refl
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_82.hex_c7.Thm_GlobalTheory_ConstTan_fst_dualMapR
import Theorems.hex_cc.hex_d6.Thm_GlobalTheory_ConstTan_fst_jet
import Theorems.hex_65.hex_c6.Thm_GlobalTheory_ConstTan_snd_dualMapR
import Theorems.hex_a2.hex_36.Thm_GlobalTheory_ConstTan_snd_jet
import Theorems.hex_62.hex_b0.Thm_GlobalTheory_Conv_coe_expandConv
import Theorems.hex_8f.hex_6f.Thm_GlobalTheory_Conv_coe_expandConvLaurent
import Theorems.hex_23.hex_c0.Thm_GlobalTheory_Conv_evLoc_algebraMap
import Theorems.hex_0f.hex_09.Thm_GlobalTheory_Conv_expandConv_u
import Theorems.hex_20.hex_95.Thm_GlobalTheory_EigenSplit_IsEquivariant_eigenMap_exact
import Theorems.hex_bf.hex_b0.Thm_GlobalTheory_EigenSplit_IsEquivariant_eigenMap_injective
import Theorems.hex_bf.hex_65.Thm_GlobalTheory_EigenSplit_IsEquivariant_eigenMap_surjective
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_d8.hex_da.Thm_GlobalTheory_Serre_IsLinearPullback_of_iso
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_6d.hex_0f.Thm_GlobalTheory_Serre_Lie_lieMult_iff_finrank
import Theorems.hex_d0.hex_64.Thm_GlobalTheory_Serre_Lie_map_comp
import Theorems.hex_88.hex_9a.Thm_GlobalTheory_Serre_Lie_map_kernel
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_33.hex_0b.Thm_GlobalTheory_TorusExtBaseChange_isPullback_pullback_map
import Theorems.hex_8f.hex_7e.Thm_GlobalTheory_TorusExt_qkMk_g
import Theorems.hex_c7.hex_2c.Thm_GlobalTheory_TorusExt_qkMk_y
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_69.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_comm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.ConstTan.fst_dualMapR
attribute [local simp] GlobalTheory.ConstTan.fst_jet
attribute [local simp] GlobalTheory.ConstTan.snd_dualMapR
attribute [local simp] GlobalTheory.ConstTan.snd_jet
attribute [local simp] GlobalTheory.Conv.coe_expandConv
attribute [local simp] GlobalTheory.Conv.coe_expandConvLaurent
attribute [local simp] GlobalTheory.Conv.evLoc_algebraMap
attribute [local simp] GlobalTheory.Conv.expandConv_u
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.Serre.mulChar_tmul
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply
attribute [local simp] GlobalTheory.TorusExt.qkMk_g
attribute [local simp] GlobalTheory.TorusExt.qkMk_y
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ConstBasis
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Serre GlobalTheory.EigenSplit
open scoped CategoryTheory.Obj TensorProduct
variable {O : Type} [CommRing O] {k : Type} [Field k]
namespace GlobalTheory.ConstBasis
theorem _root_.solution {S : Scheme.{0}} {K G B : Over S} [GrpObj K] [GrpObj G] [GrpObj B] [IsCommMonObj K]
    [IsCommMonObj G] [IsCommMonObj B] {aK : OAct O K} {aG : OAct O G} {aB : OAct O B} {i : K ⟶ G} {q : G ⟶ B}
    (hi : IsLinearHom aK aG i) (hq : IsLinearHom aG aB q) (hk : IsPullback i (toUnit K) q η[B]) [Smooth q.left]
    (t : Sp k ⟶ S) {J : Type} {σ : J → O →+* k} (hσ : IsSplitting σ) (j : J) {m n : ℕ}
    (hm : LieMult aK t (σ j) m) (hn : LieMult aB t (σ j) n) : LieMult aG t (σ j) (n + m) := by
  have := hi.isMonHom
  have := hq.isMonHom
  have : Smooth ((Over.pullback t).map q).left :=
    MorphismProperty.of_isPullback (TorusExtBaseChange.isPullback_pullback_map t q) ‹_›
  have hk' : IsPullback ((Over.pullback t).map i) (toUnit _) ((Over.pullback t).map q)
      η[(Over.pullback t).obj B] :=
    (hk.map (Over.pullback t)).of_iso (Iso.refl _) (Iso.refl _)
      (Functor.Monoidal.εIso (Over.pullback t)).symm (Iso.refl _) (by simp) (toUnit_unique _ _) (by simp)
      (by rw [Functor.obj.η_def]; simp)
  rw [Lie.lieMult_iff_finrank (isLinearPullback_pullback _ t)] at hm hn ⊢
  have he : ∀ {X : Over (Sp k)} [GrpObj X] [IsCommMonObj X] (a : OAct O X),
      Lie.eig a (σ j) = eigenSub (Module.toModuleEnd k (Lie a)) (σ j) := fun a =>
    Submodule.ext fun v => by rw [mem_eigenSub]; rfl
  rw [he] at hm hn ⊢
  have eq : ∀ {X Y : Over S} [GrpObj X] [GrpObj Y] [IsCommMonObj X] [IsCommMonObj Y] {a : OAct O X} {b : OAct O Y}
      {f : X ⟶ Y} [IsMonHom f], IsLinearHom a b f →
      IsEquivariant (Module.toModuleEnd k (Lie (a.pullback t X))) (Module.toModuleEnd k (Lie (b.pullback t Y)))
        (Lie.map _ _ ((Over.pullback t).map f)) := fun hf x v =>
    Lie.map_act_smul ⟨inferInstance, fun c => by
      exact ((Over.pullback t).map_comp _ _).symm.trans
        ((congrArg _ (hf.comm c)).trans ((Over.pullback t).map_comp _ _))⟩ x v
  obtain ⟨h₁, h₂⟩ := Lie.map_kernel (a := aG.pullback t G) (b := aB.pullback t B) (c := aK.pullback t K) hk'
  have e₁ := (eq hi).eigenMap_injective (σ j) h₁
  have e₂ := IsEquivariant.eigenMap_exact hσ (eq hi) (eq hq) j h₂
  have e₃ := IsEquivariant.eigenMap_surjective hσ (eq hq) j (map_surjective _ _ _)
  have := hm.1
  have := hn.1
  have fin := Module.Finite.of_exact e₂ e₃
  refine ⟨fin, ?_⟩
  rw [← LinearMap.finrank_range_add_finrank_ker ((eq hq).eigenMap (σ j)), LinearMap.range_eq_top.2 e₃,
    finrank_top, e₂.linearMap_ker_eq, LinearMap.finrank_range_of_inj e₁, hm.2, hn.2]
end GlobalTheory.ConstBasis
