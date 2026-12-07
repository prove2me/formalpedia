-- Prove2me | solution 1 for GlobalTheory.BKReal.OfCrystal.exists_ident
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T11:18:21.759519+00:00
-- url     : https://prove2.me/submissions/674990c8-0819-450f-9677-18352f30a346

import Mathlib
import Definitions.hex_cc.hex_78.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsIterateDerivative
import Definitions.hex_41.hex_1d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeCrystallineLattices_f7c19956c6994ea9
import Definitions.hex_68.hex_40.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PrismaticFCrystalValueLocalPrismAinfWittTensor
import Definitions.hex_80.hex_98.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FreeOfXRegularQuotientTorsionFreeScalarTower
import Definitions.hex_aa.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsBreuilKisinModuleBasisOfFCrystal
import Theorems.hex_7a.hex_23.Thm_GlobalTheory_BKReal_OfCrystal_iR_E
import Theorems.hex_ec.hex_7d.Thm_GlobalTheory_BKReal_OfCrystal_exists_iW_eq
import Theorems.hex_44.hex_44.Thm_GlobalTheory_BKReal_OfCrystal_exists_frobMat_eq
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_98.hex_39.Thm_GlobalTheory_BKReal_PiSys_iTot_frob
import Theorems.hex_fe.hex_98.Thm_GlobalTheory_BKReal_PiSys_isUnit_inclW_ev_eis
import Theorems.hex_05.hex_9f.Thm_GlobalTheory_BKReal_frobOW_inclO
import Theorems.hex_34.hex_0d.Thm_GlobalTheory_BK_coe_Eunit
import Theorems.hex_3a.hex_31.Thm_GlobalTheory_BK_hat_coe
import Theorems.hex_74.hex_90.Thm_GlobalTheory_BK_mem_tot
import Theorems.hex_dd.hex_d6.Thm_GlobalTheory_BoundedPowerSeriesDisc_evalBounded_C
import Theorems.hex_2a.hex_94.Thm_GlobalTheory_BoundedPowerSeriesDisc_evalBounded_X
import Theorems.hex_70.hex_f3.Thm_GlobalTheory_Decompl_crd_tmul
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
attribute [local simp] GlobalTheory.BK.coe_Eunit
attribute [local simp] GlobalTheory.BK.hat_coe
attribute [local simp] GlobalTheory.BoundedPowerSeriesDisc.evalBounded_C
attribute [local simp] GlobalTheory.BoundedPowerSeriesDisc.evalBounded_X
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
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.Prism GlobalTheory.BK GlobalTheory.BKReal GlobalTheory.Per PowerSeries
open GlobalTheory GlobalTheory.BKReal GlobalTheory.BKReal.OfCrystal
variable {l : ℕ} [hl : Fact l.Prime] {a : ℕ} [NeZero a] {e : ℕ} [NeZero e]
  {O : Type} (K : Type) [CommRing O] [Algebra ℤ_[l] O] [Module.Free ℤ_[l] O] [Module.Finite ℤ_[l] O]
  [NormedField K] [IsUltrametricDist K] [Algebra O K] [IsUnitBall O K] [NormedAlgebra ℚ_[l] K]
  (t : Wq l a →ₐ[ℤ_[l]] O) (ϖ : PiSys l e)
variable {K}
namespace GlobalTheory.BKReal.OfCrystal
theorem _root_.solution {V : Type} [AddCommGroup V] [Module (OW l O) V] (F : V →+ V)
    (hF : ∀ (r : OW l O) (x : V), F (r • x) = frobOW l O r • F x) {n q : ℕ}
    (b : Module.Basis (Fin n) (OW l O) V) (N : AddSubgroup V)
    (hb : ∀ j, b j ∈ N) (hN : ∀ x ∈ N, ∀ j, ∃ f, b.repr x j = iR K t ϖ f)
    (hs : ∀ f, ∀ x ∈ N, iR K t ϖ f • x ∈ N)
    (h1 : ∀ x ∈ N, ∃ k : ℕ, iR K t ϖ (fun _ => EIn l e _) ^ k • F x ∈ N)
    (c : Fin q → V) (hc : ∀ i, c i ∈ N)
    (h2 : ∀ x ∈ N, ∃ (k : ℕ) (s : Fin q → ZMod a → A O K),
      iR K t ϖ (fun _ => EIn l e _) ^ k • x = ∑ i, iR K t ϖ (s i) • F (c i)) :
    ∃ P : PhiMod O K l e a (Fin n),
      (∀ v, b.equivFun.symm (phiW t ϖ P v) = F (b.equivFun.symm v)) ∧ ∀ y, y ∈ N ↔
      ∃ (m : Vec K a (Fin n)) (hm : m ∈ P.M), y = b.equivFun.symm (toW t ϖ P ⟨m, mem_ME_of_mem_M hm⟩) := by
  have hX : ∀ i j, ∃ y, ϖ.iW t K y = b.repr (F (b j)) i := fun i j => by
    obtain ⟨k, hk⟩ := h1 _ (hb j)
    obtain ⟨f, hf⟩ := hN _ hk i
    rw [map_smul, Finsupp.smul_apply, smul_eq_mul] at hf
    exact exists_iW_eq K t ϖ hf
  choose X hX using hX
  have hY : ∀ j, ∃ y : Fin n → ZMod a → invE l e (A O K),
      b j = ∑ m, ϖ.iW t K (y m) • F (b m) := fun j => by
    obtain ⟨k, s, hk⟩ := h2 _ (hb j)
    choose f hf using fun i m => hN _ (hc i) m
    have hu : IsUnit (iR K t ϖ (fun _ => EIn l e _) ^ k) := by
      rw [iR_E]
      exact ((ϖ.isUnit_inclW_ev_eis a).map
        (Algebra.TensorProduct.includeRight : WCb l →ₐ[ℤ_[l]] OW l O)).pow k
    obtain ⟨v, hv⟩ := hu.exists_right_inv
    have h3 : ∀ m, ∃ y, ϖ.iW t K y = v * iR K t ϖ (∑ i, s i * frobAc l (f i m)) := fun m =>
      exists_iW_eq K t ϖ (k := k) (by rw [← mul_assoc, hv, one_mul])
    choose y hy using h3
    refine ⟨y, ?_⟩
    have h4 : ∀ i, F (c i) =
        ∑ m, iR K t ϖ (frobAc l (f i m)) • F (b m) := fun i => by
      conv_lhs => rw [← b.sum_repr (c i), map_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [hF, hf]
      congr 1
      exact (frobOW_inclO _).trans (congrArg (inclO l O) (ϖ.iTot_frob t K _).symm)
    rw [← one_smul (OW l O) (b j), ← hv, mul_comm, mul_smul, hk]
    simp only [hy, h4, map_sum, map_mul, mul_smul, Finset.sum_smul, ← Finset.smul_sum]
    simp only [Finset.smul_sum]
    exact Finset.sum_comm
  choose Y hY using hY
  obtain ⟨P, hP⟩ := exists_frobMat_eq t ϖ X (fun m j => Y j m) fun i j => by
    have h3 := congrArg (b.repr · i) (hY j)
    simp only [map_sum, map_smul, Finset.sum_apply', Finsupp.smul_apply, smul_eq_mul, ← hX, b.repr_self,
      Finsupp.single_apply] at h3
    simpa only [mul_comm, eq_comm (a := j)] using h3.symm
  simp only [hX] at hP
  have hj : ∀ v, b.equivFun.symm (phiW t ϖ P v) = F (b.equivFun.symm v) := fun v => by
    rw [b.equivFun_symm_apply, b.equivFun_symm_apply, map_sum]
    have h0 : ∀ i, phiW t ϖ P v i = ∑ j, frobMat t ϖ P i j * frobOW l O (v j) := fun _ => rfl
    simp only [h0, hP, Finset.sum_smul, hF]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    conv_rhs => rw [← b.sum_repr (F (b j)), Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [smul_smul, mul_comm]
  have hW : ∀ (m : Vec K a (Fin n)) (hm : m ∈ P.M) i, toW t ϖ P ⟨m, mem_ME_of_mem_M hm⟩ i =
      iR K t ϖ fun τ => ⟨m τ i, mem_tot.1 hm τ i⟩ := fun m hm i =>
    ϖ.iW_of_mem t K fun τ => ⟨m τ i, mem_tot.1 hm τ i⟩
  refine ⟨P, hj, fun y => ⟨fun hy => ?_, ?_⟩⟩
  · choose f hf using hN y hy
    refine ⟨fun τ i => f i τ, mem_tot.2 fun τ i => (f i τ).2, ?_⟩
    rw [b.equivFun_symm_apply]
    conv_lhs => rw [← b.sum_repr y]
    exact Finset.sum_congr rfl fun i _ => by rw [hW _ (mem_tot.2 fun τ i => (f i τ).2), hf]
  · rintro ⟨m, hm, rfl⟩
    rw [b.equivFun_symm_apply]
    exact sum_mem fun i _ => by rw [hW m hm]; exact hs _ _ (hb i)
end GlobalTheory.BKReal.OfCrystal
