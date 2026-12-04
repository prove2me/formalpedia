-- Prove2me | solution 1 for GlobalTheory.HWL.Cmp.PerMap.exists_isPer
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T09:35:57.235155+00:00
-- url     : https://prove2.me/submissions/993b5f55-0f37-4942-a7aa-40ff185d84aa

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_d9.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ConvZero
import Definitions.hex_05.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_SandZero
import Definitions.hex_3a.hex_25.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PeriodDiscExtensionTateElement
import Definitions.hex_ce.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TiltWittEqZeroOfPrimeMulEqZero
import Definitions.hex_75.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocAinfUntiltEpsOneEqZeta
import Definitions.hex_31.hex_72.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsWachModulePeriodMapToBcris
import Theorems.hex_88.hex_a7.Thm_GlobalTheory_HWL_Cmp_PerMap_Val_exists
import Theorems.hex_67.hex_2b.Thm_GlobalTheory_HWL_Cmp_PerMap_Val_spec
import Theorems.hex_00.hex_21.Thm_GlobalTheory_HWL_Cmp_PerMap_Val_unique
import Theorems.hex_30.hex_e5.Thm_GlobalTheory_HWL_Cmp_PerMap_Val_smul
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_00.hex_16.Thm_GlobalTheory_Decompl_Near_add
import Theorems.hex_2d.hex_74.Thm_GlobalTheory_Decompl_Near_zero
import Theorems.hex_70.hex_f3.Thm_GlobalTheory_Decompl_crd_tmul
import Theorems.hex_ca.hex_32.Thm_GlobalTheory_HWL_Cmp_actS_one_tmul
import Theorems.hex_85.hex_3c.Thm_GlobalTheory_HWL_Cmp_actS_tmul
import Theorems.hex_6a.hex_55.Thm_GlobalTheory_HWL_Cmp_map_actS
import Theorems.hex_2d.hex_f1.Thm_GlobalTheory_MemLoc_CrisUnique_unique
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_30.hex_e8.Thm_Reformulated_AutPerF_BcrisPlus_liftFracWitt_algebraMap
import Theorems.hex_aa.hex_eb.Thm_Reformulated_AutPerF_BcrisPlus_theta_algebraMap
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_cc.hex_11.Thm_Reformulated_AutPerF_Bcris_toBdR_algebraMap_padic
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_81.hex_a5.Thm_Reformulated_AutPerF_Bst_monodromy_u
import Theorems.hex_a7.hex_f0.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_C
import Theorems.hex_93.hex_32.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_X
import Theorems.hex_1c.hex_d6.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap
import Theorems.hex_9e.hex_63.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap_padic
import Theorems.hex_1b.hex_8b.Thm_Reformulated_AutPerF_Bst_toBdR_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_87.hex_ea.Thm_Reformulated_AutPerF_PFlat_coe_smul
import Theorems.hex_b4.hex_18.Thm_Reformulated_AutPerF_PFlat_div_self
import Theorems.hex_e4.hex_d8.Thm_Reformulated_AutPerF_PFlat_twist_div
import Theorems.hex_e5.hex_ba.Thm_Reformulated_AutPerF_PFlat_twist_div_self
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_e3.hex_90.Thm_Reformulated_AutPerF_tateModule_coe_smul
import Theorems.hex_0e.hex_48.Thm_Reformulated_AutPerF_thetaC_algClToBdRPlus
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.Decompl.crd_tmul
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.Bcris.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BcrisPlus.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.BcrisPlus.theta_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_u
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_C
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_X
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.PFlat.div_self
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div_self
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_algClToBdRPlus
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HWL GlobalTheory.HWL.Cmp GlobalTheory.HWL.Cmp.PerMap
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.HWL GlobalTheory.HWL.Cmp
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL]
    [CommRing O] [Algebra O LL] [TopologicalSpace LL] {v : AddValuation LL (WithTop ℚ)} {n s : ℕ}
    {Γ : WGam PD LL O v n s}
    {R : WSer Γ} {Zl Ai : Type} [CommRing Zl] [CommRing Ai] [Algebra Zl O] [Algebra Zl Ai]
    {RW : Type} [CommRing RW] [Algebra O RW]
    {inclR : (O ⊗[Zl] Ai) →ₐ[O] RW} {φR : RW →ₐ[O] RW} {gR : G → (RW →ₐ[O] RW)} {πA : O ⊗[Zl] Ai}
    {I : WIo R (O ⊗[Zl] Ai) RW inclR φR gR πA} {E : WEt I} {zl : PowerSeries Zl →+* LetA O n}
namespace GlobalTheory.HWL.Cmp.PerMap
theorem _root_.solution (Mo : WN E zl) (β : O ⊗[Zl] Ai →+* LL ⊗[Qp] B) (ιA : Ai →+* B) (ιdR : Ai →+* BdR) (p1 : Ai)
    (hβ₀ : ∀ (o : O) (w : Ai), β (o ⊗ₜ[Zl] w) = algebraMap O LL o ⊗ₜ[Qp] ιA w)
    (hdR : ∀ w, ιdR w = PD.ι (ιA w)) (hinj : Function.Injective inclR) (hu : IsUnit (ιA p1))
    (gA : G → (O ⊗[Zl] Ai →ₐ[O] O ⊗[Zl] Ai)) (hg1 : ∀ g r, inclR (gA g r) = gR g (inclR r))
    (hg2 : ∀ g r, β (gA g r) =
      Algebra.TensorProduct.map (AlgHom.id Qp LL) ((PD.actB g).toAlgHom.restrictScalars Qp) (β r))
    (φA : O ⊗[Zl] Ai →ₐ[O] O ⊗[Zl] Ai) (hφ1 : ∀ r, inclR (φA r) = φR (inclR r))
    (hφ2 : ∀ r, β (φA r) = Algebra.TensorProduct.map (AlgHom.id Qp LL) PD.φ (β r))
    (hS : ∀ T : LocLat G Qp LL O, IsCrys PD T.ρ → ∃ m : ℕ, Sand Mo T ((1 : O) ⊗ₜ[Zl] (p1 ^ m))) :
    ∃ βdR bT, IsPer Mo (β.comp I.io.toRingHom) ιdR p1 βdR bT := by
  classical
  have hβ : ∀ (o : O) (r : O ⊗[Zl] Ai), β (o • r) = algebraMap O LL o • β r := by
    intro o r
    induction r using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [smul_add, map_add, ha, hb]
    | tmul a w => rw [smul_tmul', hβ₀, hβ₀, smul_tmul', smul_eq_mul, smul_eq_mul, map_mul]
  have hex : ∀ T : LocLat G Qp LL O, ∀ x : ↥(Mo.N T), ∃ z, IsCrys PD T.ρ → Val β hβ inclR T (E.jD T x) z := by
    intro T x
    by_cases hT : IsCrys PD T.ρ
    · obtain ⟨m, hm, -⟩ := hS T hT
      obtain ⟨y, hy⟩ := hm x x.2
      have hun : IsUnit (β ((1 : O) ⊗ₜ[Zl] (p1 ^ m))) := by
        rw [hβ₀, map_one, map_pow]
        exact (hu.pow m).map (Algebra.TensorProduct.includeRight : B →ₐ[Qp] LL ⊗[Qp] B)
      obtain ⟨z, hz⟩ := Val.exists (hβ := hβ) hun hy
      exact ⟨z, fun _ => hz⟩
    · exact ⟨0, fun h => absurd h hT⟩
  choose b hb using hex
  let bT : ∀ T : LocLat G Qp LL O, ↥(Mo.N T) →+ T.V ⊗[Qp] B := fun T =>
    if hT : IsCrys PD T.ρ then
      AddMonoidHom.mk' (b T) (fun x y => (hb T (x + y) hT).unique hinj (by
        rw [Submodule.coe_add, map_add]
        exact (hb T x hT).add (hb T y hT)))
    else 0
  have hv : ∀ T : LocLat G Qp LL O, IsCrys PD T.ρ → ∀ x : ↥(Mo.N T), Val β hβ inclR T (E.jD T x) (bT T x) := by
    intro T hT x
    simp only [bT, dif_pos hT]
    exact hb T x hT
  have hj : ∀ (T : LocLat G Qp LL O) (a : LetA O n) (x : E.DD T), E.jD T (a • x) = inclR (I.io a) • E.jD T x := by
    intro T a x
    rw [← algebraMap_smul R.EE a x, E.jD_smul, I.ioE_ext]
  refine ⟨fun T => (ιV PD (LL := LL) (V := T.V)).toAddMonoidHom.comp (βB β hβ T), bT, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro T a w t
    change ιV PD (LL := LL) (V := T.V) (βB β hβ T _) = _
    rw [βB_tmul, hβ₀, actS_tmul, hdR, mul_one, algebraMap_smul]
    rfl
  · intro T hT a x
    refine (hv T hT (a • x)).unique hinj ?_
    rw [Submodule.coe_smul, hj]
    exact (hv T hT x).smul _
  · intro T hT g x
    refine (hv T hT _).unique hinj ?_
    change Val β hβ inclR T (E.jD T (E.γD T (Γ.resΓ g) x)) _
    rw [E.jD_act]
    exact Val.map (T.ρ g) (T.actT g) (fun _ => rfl) (gA g) (gR g) _ (hg1 g) (hg2 g) (hv T hT x)
  · intro T hT x m hx
    refine (hv T hT _).unique hinj ?_
    change Val β hβ inclR T (E.jD T (R.Q ^ m • E.φD T x)) _
    rw [hj, E.jD_φ]
    exact (Val.map LinearMap.id LinearMap.id (fun _ => rfl) φA φR _ hφ1 hφ2 (hv T hT x)).smul _
  · intro T T' f hT hT' x hx
    refine (hv T' hT' _).unique hinj ?_
    change Val β hβ inclR T' (E.jD T' (E.map f x)) _
    rw [E.jD_map]
    exact Val.map (inclR := inclR) f.f _ (fun _ => rfl) (AlgHom.id O _) (AlgHom.id O _) (AlgHom.id Qp B) (fun _ => rfl)
      (fun r => by simp) (hv T hT x)
  · intro T hT x k y hy
    rw [← map_pow] at hy
    change ιV PD (LL := LL) (V := T.V) (βB β hβ T _) = _
    rw [(hv T hT x).spec hinj hy, Algebra.TensorProduct.tmul_pow, one_pow, hβ₀, map_one]
    refine (map_actS (LinearMap.id : T.V →ₗ[LL] T.V) (PD.ι.restrictScalars Qp) _ _).trans ?_
    rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, actS_one_tmul, ← map_pow, hdR]
    rfl
end GlobalTheory.HWL.Cmp.PerMap
