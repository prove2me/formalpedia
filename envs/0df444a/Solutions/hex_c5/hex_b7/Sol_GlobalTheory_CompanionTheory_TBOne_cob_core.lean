-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.TBOne.cob_core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T03:08:18.715489+00:00
-- url     : https://prove2.me/submissions/622638f7-8909-4a67-b270-b65f126478df

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_82.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExpStar
import Definitions.hex_aa.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_XiQuotientInvariantsLiftRationally
import Definitions.hex_31.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteDimensionalKsOfGood
import Definitions.hex_68.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DeRhamSubrepQuotientAndStrictness
import Definitions.hex_f9.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DeRhamRepresentationTensorComparison
import Definitions.hex_fb.hex_08.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DeRhamFilQuotientXiPowerAinf
import Definitions.hex_0a.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NonemptyThetaOnBdRPlusPeriodData
import Definitions.hex_d5.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SesLatticeTrivialQuotient
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_dd.hex_d6.Thm_GlobalTheory_BoundedPowerSeriesDisc_evalBounded_C
import Theorems.hex_2a.hex_94.Thm_GlobalTheory_BoundedPowerSeriesDisc_evalBounded_X
import Theorems.hex_8f.hex_b4.Thm_GlobalTheory_DRFil_actVdR_tmul
import Theorems.hex_ee.hex_50.Thm_GlobalTheory_DeRhamCompare_co_tmul
import Theorems.hex_7c.hex_f8.Thm_GlobalTheory_InvariantLift_Phi_tmul
import Theorems.hex_9e.hex_53.Thm_GlobalTheory_InvariantLift_co_Phi
import Theorems.hex_59.hex_9d.Thm_GlobalTheory_InvariantLift_co_sum
import Theorems.hex_a6.hex_aa.Thm_GlobalTheory_InvariantLift_mem_range_iff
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
import Theorems.hex_b4.hex_18.Thm_Reformulated_AutPerF_PFlat_div_self
import Theorems.hex_e4.hex_d8.Thm_Reformulated_AutPerF_PFlat_twist_div
import Theorems.hex_e5.hex_ba.Thm_Reformulated_AutPerF_PFlat_twist_div_self
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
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
attribute [local simp] GlobalTheory.BoundedPowerSeriesDisc.evalBounded_C
attribute [local simp] GlobalTheory.BoundedPowerSeriesDisc.evalBounded_X
attribute [local simp] GlobalTheory.DRFil.actVdR_tmul
attribute [local simp] GlobalTheory.DeRhamCompare.co_tmul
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TBOne
open TensorProduct Module GlobalTheory.InvariantLift
variable {R F T V B M : Type} [CommRing R] [Field F] [Algebra R F] [AddCommGroup T] [Module R T]
  [AddCommGroup V] [Module F V] [AddCommGroup B] [Module F B] [AddCommGroup M] [Module R M]
namespace GlobalTheory.CompanionTheory.TBOne
theorem _root_.solution {ι : Type} [Fintype ι] (bT : Basis ι R T) (bV : Basis ι F V)
    (i : T →+ V) (hi : ∀ (c : R) t, i (c • t) = algebraMap R F c • i t) (β : M →+ B)
    (hβ : ∀ (c : R) m, β (c • m) = algebraMap R F c • β m) (hb : ∀ k, i (bT k) = bV k)
    (r : R) (Sa Sb : Submodule F B) (Nb : Submodule R M)
    (hbb : ∀ m, β m ∈ Sb ↔ m ∈ Nb)
    (hden : ∀ x ∈ Sa, ∃ (k : ℕ) (m : M), algebraMap R F r ^ k • x - β m ∈ Sb)
    {G : Type} (ρT : G → T →ₗ[R] T) (ρM : G → M →ₗ[R] M) (ρV : G → V →ₗ[F] V) (ρB : G → B →ₗ[F] B)
    (hiρ : ∀ g t, i (ρT g t) = ρV g (i t)) (hβρ : ∀ g m, β (ρM g m) = ρB g (β m))
    (hSb : ∀ g, ∀ x ∈ Sb, ρB g x ∈ Sb)
    (qb : G → (M ⧸ Nb) →ₗ[R] (M ⧸ Nb))
    (hqb : ∀ g m, qb g (Submodule.Quotient.mk m) = Submodule.Quotient.mk (ρM g m))
    (y : V ⊗[F] B) (hy : y ∈ LinearMap.range (LinearMap.lTensor V Sa.subtype))
    (c : G → T) (one : M)
    (hc : ∀ g, TensorProduct.map (ρV g) (ρB g) y - y = i (c g) ⊗ₜ[F] β one) :
    ∃ (k : ℕ) (x : T ⊗[R] (M ⧸ Nb)), ∀ g,
      r ^ k • (c g ⊗ₜ[R] (Submodule.Quotient.mk one : M ⧸ Nb)) =
        TensorProduct.map (ρT g) (qb g) x - x := by
  classical
  set Φ := Phi i hi β hβ with hΦ
  have hco : ∀ x k, co bV k (Φ x) = β (co bT k x) := co_Phi bT bV i hi β hβ hb
  have hker : ∀ x, Φ x ∈ LinearMap.range (LinearMap.lTensor V Sb.subtype) ↔
      LinearMap.lTensor T Nb.mkQ x = 0 := by
    intro x
    rw [← LinearMap.mem_ker, lTensor_mkQ, mem_range_iff bV, mem_range_iff bT]
    simp only [hco, hbb]
  have hequi : ∀ g x, Φ (TensorProduct.map (ρT g) (ρM g) x) =
      TensorProduct.map (ρV g) (ρB g) (Φ x) := by
    intro g x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul t m => simp only [hΦ, map_tmul, Phi_tmul, hiρ, hβρ]
    | add x y hx hy => simp only [map_add, hx, hy]
  have hsm : ∀ (c : R) x, Φ (c • x) = algebraMap R F c • Φ x := by
    intro c x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul t m => rw [smul_tmul', hΦ, Phi_tmul, Phi_tmul, hi, smul_tmul']
    | add x y hx hy => simp only [smul_add, map_add, hx, hy]
  have hq : ∀ g x,
      TensorProduct.map (ρT g) (qb g) (LinearMap.lTensor T Nb.mkQ x) =
        LinearMap.lTensor T Nb.mkQ (TensorProduct.map (ρT g) (ρM g) x) := by
    intro g x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul t m => simp [hqb]
    | add x y hx hy => simp only [map_add, hx, hy]
  rw [mem_range_iff bV] at hy
  choose n m hm using fun k => hden _ (hy k)
  set N := ∑ k, n k with hN
  have hle : ∀ k, n k ≤ N := fun k =>
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
  set x' : T ⊗[R] M := ∑ k, bT k ⊗ₜ[R] (r ^ (N - n k) • m k) with hx'
  have hx : algebraMap R F r ^ N • y - Φ x' ∈ LinearMap.range (LinearMap.lTensor V Sb.subtype) := by
    rw [mem_range_iff bV]
    intro k
    rw [map_sub, map_smul, hco, hx', co_sum, hβ, map_pow]
    have := Sb.smul_mem (algebraMap R F r ^ (N - n k)) (hm k)
    rwa [smul_sub, smul_smul, ← pow_add, Nat.sub_add_cancel (hle k)] at this
  refine ⟨N, LinearMap.lTensor T Nb.mkQ x', fun g => ?_⟩
  have h1 : TensorProduct.map (ρV g) (ρB g) (algebraMap R F r ^ N • y - Φ x') ∈
      LinearMap.range (LinearMap.lTensor V Sb.subtype) := by
    obtain ⟨u, hu⟩ := hx
    rw [← hu]
    clear hu
    induction u using TensorProduct.induction_on with
    | zero => simp
    | tmul t m => exact ⟨ρV g t ⊗ₜ[F] ⟨_, hSb g _ m.2⟩, rfl⟩
    | add x y hx hy => rw [map_add, map_add]; exact Submodule.add_mem _ hx hy
  have h2 : Φ (r ^ N • (c g ⊗ₜ[R] one)) = algebraMap R F r ^ N • (i (c g) ⊗ₜ[F] β one) := by
    rw [hsm, hΦ, Phi_tmul, map_pow]
  have h3 : LinearMap.lTensor T Nb.mkQ (r ^ N • (c g ⊗ₜ[R] one)) =
      r ^ N • (c g ⊗ₜ[R] (Submodule.Quotient.mk one : M ⧸ Nb)) := by
    rw [map_smul]; rfl
  rw [← h3, hq, ← map_sub, ← sub_eq_zero, ← map_sub, ← hker, map_sub, map_sub, hequi, h2, ← hc g]
  have e : ∀ (a : F) (y y' p p' : V ⊗[F] B),
      -((a • y - p) - (a • y' - p')) = a • (y' - y) - (p' - p) := by
    intro a y y' p p'
    rw [smul_sub]
    abel
  have h4 := Submodule.neg_mem _ (Submodule.sub_mem _ hx h1)
  rw [map_sub, map_smul, e] at h4
  exact h4
end GlobalTheory.CompanionTheory.TBOne
