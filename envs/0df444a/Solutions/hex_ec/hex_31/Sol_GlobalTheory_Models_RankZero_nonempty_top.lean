-- Prove2me | solution 1 for GlobalTheory.Models.RankZero.nonempty_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T20:55:22.185486+00:00
-- url     : https://prove2.me/submissions/eb75d72d-3abc-4c35-92b4-ec5bc627ef5f

import Mathlib
import Definitions.hex_6f.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_SystemPrimesDistinctLevelsGeThree
import Definitions.hex_05.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsPullCubicalOfIso
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_4f.hex_46.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_BijectiveRestrictPointsOfEtaleOfHenselian
import Definitions.hex_02.hex_27.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsReducedAlgebraOfSmoothOfIsNoetherianRing
import Definitions.hex_bd.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ConnectedSpaceSpecOfIsLocalRing
import Definitions.hex_79.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CmModelCoefficientSubringDedekindCompatibleEmbed
import Definitions.hex_64.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_SqrtNegDiscMemCoeffField
import Definitions.hex_21.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CardTorsionAbelianVariety
import Definitions.hex_58.hex_f8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_ThetaMove
import Definitions.hex_39.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaCore
import Definitions.hex_b1.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsQProjOverOfIsIso
import Theorems.hex_29.hex_fc.Thm_GlobalTheory_Models_RankZero_isIso_moduli
import Theorems.hex_3f.hex_66.Thm_GlobalTheory_Models_RankZero_eq_inc
import Theorems.hex_cd.hex_e8.Thm_GlobalTheory_Models_RankZero_restr_comp
import Theorems.hex_2a.hex_c0.Thm_GlobalTheory_Models_RankZero_isIso_top
import Theorems.hex_c5.hex_43.Thm_GlobalTheory_Models_RankZero_siegel_zero
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_a7.hex_5e.Thm_GlobalTheory_AbLaw_SecOnR_compat
import Theorems.hex_81.hex_4b.Thm_GlobalTheory_AbLaw_SecOnR_flat
import Theorems.hex_71.hex_f6.Thm_GlobalTheory_AbLaw_SecOn_flat
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_e1.hex_7f.Thm_GlobalTheory_BaseRing_isDedekindDomain_RZ
import Theorems.hex_03.hex_77.Thm_GlobalTheory_Descent_flat
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_f0.hex_d0.Thm_GlobalTheory_FinEt_IsSplitOfRank_of_isPullback
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_f8.hex_c6.Thm_GlobalTheory_KuennethOne_appLE_rs
import Theorems.hex_1e.hex_6f.Thm_GlobalTheory_KuennethOne_rs_appLE
import Theorems.hex_58.hex_09.Thm_GlobalTheory_KuennethOne_rs_rs
import Theorems.hex_d5.hex_c5.Thm_GlobalTheory_KuennethOne_rs_self
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_4a.hex_5d.Thm_GlobalTheory_Models_Inhab_good_zeroTriple
import Theorems.hex_08.hex_6f.Thm_GlobalTheory_Models_Inhab_isProjOver_id
import Theorems.hex_11.hex_a9.Thm_GlobalTheory_Models_Inhab_isProper_zeroTriple
import Theorems.hex_b5.hex_44.Thm_GlobalTheory_MulPull_HasGen_inv
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_90.hex_17.Thm_ReciprocityTheory_ChartRestriction_G_Chart_spMap_comp
import Theorems.hex_fe.hex_32.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_compat
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_16.hex_16.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_spMap_comp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AbLaw.CechOne.kerEquiv_val
attribute [local simp] GlobalTheory.AbLaw.SecOnR.baseChangeEquiv_tmul
attribute [local simp] GlobalTheory.AbLaw.cechLBBaseChangeIso_hom
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.KuennethOne.appLE_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_appLE
attribute [local simp] GlobalTheory.KuennethOne.rs_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_self
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct Pointwise
open GlobalTheory.Models
noncomputable section
open GlobalTheory GlobalTheory.Models GlobalTheory.Models.RankZero
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {n N : ℕ}
namespace GlobalTheory.Models.RankZero
theorem _root_.solution (hc : Count) (hD : D.p + D.q = 0) (Xo : ∀ l : Level H, Moduli D l) {J : ℕ} (hn : n.Prime)
    (hJ : 1 ≤ J) : Nonempty (Top Xo n (n ^ J)) := by
  have h₁ : 1 < n ^ J := Nat.one_lt_pow (by omega) hn.one_lt
  have : IsDedekindDomain (RZ H n (n ^ J)) :=
    BaseRing.isDedekindDomain_RZ (HostModel.level H (n ^ J) (by omega)) hn.pos (dvd_refl (n ^ J))
  let Z := Sp (RZ H n (n ^ J))
  have hz := isIso_zeroTriple (H := H) Z
  have hab : abLocus (Inhab.zeroTriple H Z).G = Set.univ := Inhab.abLocus_eq_univ _ (Inhab.isProper_zeroTriple Z)
  have htop := isIso_top Z
  have hX := fun l => isIso_moduli hc hD (Xo l)
  let m : ∀ l h, SABMap (Xo l).univ.t (Inhab.zeroTriple H Z) ((Xo l).s ≫ spMap (inc n l h)) :=
    fun l h => (nonempty_sabMap (hX l).2 hz _).some
  obtain ⟨mU⟩ := nonempty_sabMap (isIso_zeroTriple (H := H) (⊤ : Z.Opens).toScheme) hz (⊤ : Z.Opens).ι
  refine ⟨{ Z := Z, s := 𝟙 _, normal := ZJ.isNormalScheme_sp _, proj := Inhab.isProjOver_id _, flat := inferInstance
            t := Inhab.zeroTriple H Z, qproj := isQProjOver_of_isIso _ inferInstance
            good := Inhab.good_zeroTriple Z, ga := hab ▸ Set.subset_univ _
            a := fun l h => (Xo l).s ≫ spMap (inc n l h), m := m
            fin := fun l h β hβ => ?_, compat := fun l l' h h' r ν k hk hr _ => ?_
            sym := fun l h r _ _ σ hσ hr _ => ?_
            U := ⊤, U_eq := hab.symm, MM := Z, sM := 𝟙 _, tM := Inhab.zeroTriple H Z, lev := fun _ => 1
            MM_red := inferInstance, MM_flat := inferInstance, MM_ab := Inhab.isProper_zeroTriple Z
            u := (⊤ : Z.Opens).ι, u_over := rfl, u_fin := inferInstance, u_surj := inferInstance
            u_gen := ⟨⊤, fun _ _ => trivial, inferInstance⟩
            tU := Inhab.zeroTriple H _, mU := mU, mM := mU
            lev_eq := fun l h a' x y ha hy => ?_, sieg := fun p hp hpn => ?_ }⟩
  · obtain rfl := eq_inc h hβ
    have := (hX l).1
    have := isIso_top (pullback (𝟙 Z) (spMap (inc n l h)))
    refine ⟨⊤, (Xo l).s ≫ inv (pullback.snd _ _) ≫ inv (Scheme.Opens.ι ⊤), by rw [hab]; rfl, inferInstance,
      inferInstance, ?_, by simp⟩
    have e : pullback.fst (𝟙 Z) (spMap (inc n l h)) = pullback.snd _ _ ≫ spMap (inc n l h) :=
      (Category.comp_id _).symm.trans pullback.condition
    rw [e]
    simp
  · have e : r ≫ (Xo l).s ≫ spMap (inc n l h) = (Xo l').s ≫ spMap (inc n l' h') := by
      rw [← Category.assoc, hr, Category.assoc, spMap_comp, eq_inc h' (β := k.comp (inc n l h)) fun x => hk _]
    refine ⟨e, left_unique hz ?_⟩
    rw [Category.assoc, (m l h).cart.1.w, (m l' h').cart.1.w, ← Category.assoc, ν.cart.1.w, Category.assoc, e]
  · have hσ' : σ.symm (baseKA l).ρ = (baseKA l).ρ := σ.symm_apply_eq.2 hσ.symm
    refine ⟨⟨spMap (restr h σ.toRingHom hσ), spMap (restr h σ.symm.toRingHom hσ'),
      restr_comp h _ _ _ _ σ.apply_symm_apply, restr_comp h _ _ _ _ σ.symm_apply_apply⟩, ?_⟩
    rw [← Category.assoc, hr, Category.assoc, Category.assoc, spMap_comp, spMap_comp]
    rfl
  · rw [← Category.assoc, ha]
    exact hy.trans (sec_comm hz (m l h).cart.1.w _ _)
  · obtain ⟨Ag, bas, e₁, e₂⟩ := siegel_zero (H := H) hc hD (g := Module.finrank ℚ E / 2 * (D.p + D.q))
      (by rw [hD, mul_zero]) hp h₁ (((Nat.coprime_primes hn hp).2 hpn.symm).pow_left J)
    exact ⟨Ag, bas, e₁, fun O _ _ z b _ _ _ T sT f tT ν levT hpb _ => e₂ O z T sT tT levT
      (MorphismProperty.of_isPullback (P := MorphismProperty.isomorphisms _) hpb (inferInstanceAs (IsIso (𝟙 Z))))
      (MorphismProperty.of_isPullback (P := MorphismProperty.isomorphisms _) ν.cart.1 hz)⟩
end GlobalTheory.Models.RankZero
