-- Prove2me | solution 1 for Formalism.MainNotions.PairMembershipBlocks.Fdig_der_lt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-10T12:18:52.712965+00:00
-- url     : https://prove2.me/submissions/cc697c3f-1404-4abc-bce9-ed64d02cd0e3

import Definitions.hex_60.hex_b6.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_DigOKAddInl
import Definitions.hex_03.hex_63.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_TouchCOfMem
import Theorems.hex_e5.hex_43.Thm_Formalism_MainNotions_PairMembershipBlocks_Pof_inr
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_9d.hex_1b.Thm_Formalism_GM_FrozenVariableComponents_comb_castSucc
import Theorems.hex_6e.hex_62.Thm_Formalism_GM_FrozenVariableComponents_comb_last
import Theorems.hex_10.hex_3f.Thm_Formalism_GM_FrozenVariableComponents_etaPart_apply
import Theorems.hex_68.hex_34.Thm_Formalism_GM_FrozenVariableComponents_etaPart_comb
import Theorems.hex_9d.hex_6b.Thm_Formalism_GM_FrozenVariableComponents_llPart_apply
import Theorems.hex_dc.hex_c6.Thm_Formalism_GM_FrozenVariableComponents_llPart_comb
import Theorems.hex_3b.hex_cb.Thm_Formalism_GM_M_FB_evVal_castSucc
import Theorems.hex_b5.hex_f9.Thm_Formalism_GM_M_FB_evVal_last
import Theorems.hex_7a.hex_72.Thm_Formalism_GM_M_FB_ext_castSucc
import Theorems.hex_27.hex_4e.Thm_Formalism_GM_M_FB_ext_last
import Theorems.hex_12.hex_5c.Thm_Formalism_GM_M_FB_res_apply
import Theorems.hex_f0.hex_3f.Thm_Formalism_GM_M_FB_res_ext
import Theorems.hex_21.hex_b4.Thm_Formalism_GM_M_FB_snoc_deg_castSucc
import Theorems.hex_65.hex_e6.Thm_Formalism_GM_M_FB_snoc_deg_last
import Theorems.hex_47.hex_68.Thm_Formalism_GM_M_FB_snoc_vec_castSucc
import Theorems.hex_0d.hex_48.Thm_Formalism_GM_M_FB_snoc_vec_last
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_c0.hex_47.Thm_Formalism_MainNotions_G_GLWeightTheory_homRepresentation_apply
import Theorems.hex_8a.hex_2d.Thm_Formalism_MainNotions_G_GLWeightTheory_prodRepresentation_apply
import Theorems.hex_43.hex_ca.Thm_Formalism_MainNotions_G_GLWeightTheory_restrictRepresentation_coe
import Theorems.hex_42.hex_88.Thm_Formalism_MainNotions_G_GLWeightTheory_restricted_operator_coe
import Theorems.hex_9b.hex_c4.Thm_Formalism_MainNotions_PairMembershipBlocks_Fdig_mono
import Theorems.hex_df.hex_a0.Thm_Formalism_MainNotions_PairMembershipBlocks_liftVar_inj
import Theorems.hex_41.hex_a0.Thm_Formalism_MainNotions_Pf14_mulV_coe
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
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
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GM.FrozenVariableComponents.comb_castSucc
attribute [local simp] Formalism.GM.FrozenVariableComponents.comb_last
attribute [local simp] Formalism.GM.FrozenVariableComponents.etaPart_apply
attribute [local simp] Formalism.GM.FrozenVariableComponents.etaPart_comb
attribute [local simp] Formalism.GM.FrozenVariableComponents.llPart_apply
attribute [local simp] Formalism.GM.FrozenVariableComponents.llPart_comb
attribute [local simp] Formalism.GM.M.FB.evVal_castSucc
attribute [local simp] Formalism.GM.M.FB.evVal_last
attribute [local simp] Formalism.GM.M.FB.ext_castSucc
attribute [local simp] Formalism.GM.M.FB.ext_last
attribute [local simp] Formalism.GM.M.FB.res_apply
attribute [local simp] Formalism.GM.M.FB.res_ext
attribute [local simp] Formalism.GM.M.FB.snoc_deg_castSucc
attribute [local simp] Formalism.GM.M.FB.snoc_deg_last
attribute [local simp] Formalism.GM.M.FB.snoc_vec_castSucc
attribute [local simp] Formalism.GM.M.FB.snoc_vec_last
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.G.GLWeightTheory.homRepresentation_apply
attribute [local simp] Formalism.MainNotions.G.GLWeightTheory.prodRepresentation_apply
attribute [local simp] Formalism.MainNotions.G.GLWeightTheory.restrictRepresentation_coe
attribute [local simp] Formalism.MainNotions.G.GLWeightTheory.restricted_operator_coe
attribute [local simp] Formalism.MainNotions.Pf14.mulV_coe
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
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
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus


section
noncomputable section
open MvPolynomial Finset Classical
namespace Formalism.MainNotions.PairMembershipBlocks
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords Formalism.MainNotions.G.GLWeightTheory
variable {p : ℕ} {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {r J : ℕ} (Dt : SignedChainData p O r J)
private theorem X_mul_monomialPlaneCoefficients {σ R : Type} [CommSemiring R] (w : σ) (mo : σ →₀ ℕ) (c : R) :
    (X w : MvPolynomial σ R) * monomial mo c = monomial (Finsupp.single w 1 + mo) c := by
  rw [monomial_single_add, pow_one]
private theorem liftMon_apply_liftVar (mo : TL J Dt.nL r × Fin r →₀ ℕ) (w : TL J Dt.nL r × Fin r) :
    liftMon Dt mo (Dt.liftVar w) = mo w / Pof Dt w := by
  unfold liftMon
  rw [Finsupp.mapDomain_apply (liftVar_inj Dt)]
  simp [liftE, Finsupp.onFinset_apply]
private theorem liftMon_eq_add_single_of_eq_off (mo mo' : TL J Dt.nL r × Fin r →₀ ℕ) (v : TL J Dt.nL r × Fin r) (d : ℕ)
    (h1 : ∀ w, w ≠ v → mo' w = mo w) (h2 : mo' v / Pof Dt v = mo v / Pof Dt v + d) :
    liftMon Dt mo' = liftMon Dt mo + Finsupp.single (Dt.liftVar v) d := by
  unfold liftMon
  rw [← Finsupp.mapDomain_single, ← Finsupp.mapDomain_add]
  congr 1
  ext w
  simp only [liftE, Finsupp.onFinset_apply, Finsupp.add_apply, Finsupp.single_apply]
  split_ifs with hw
  · subst hw
    exact h2
  · rw [h1 w (Ne.symm hw), add_zero]
private theorem inr_pair_ne_of_ne {j j0 : ZMod J} {m m0 a a0 : Fin r} (hk : ((j, m), a) ≠ ((j0, m0), a0)) :
    ((⟨j, Sum.inr m⟩, a) : TL J Dt.nL r × Fin r) ≠ (⟨j0, Sum.inr m0⟩, a0) := by
  intro he
  apply hk
  simp only [Prod.mk.injEq, Sigma.mk.inj_iff] at he
  obtain ⟨⟨rfl, he⟩, rfl⟩ := he
  simp at he
  subst he
  rfl
private theorem digOK_iff_update_of_eq_off_inr (j0 : ZMod J) (m0 a0 : Fin r) (rho : (ZMod J × Fin r) × Fin r → ℕ) (x : ℕ)
    (mo mo' : TL J Dt.nL r × Fin r →₀ ℕ)
    (h1 : ∀ w, w ≠ ((⟨j0, Sum.inr m0⟩, a0) : TL J Dt.nL r × Fin r) → mo' w = mo w)
    (h2 : mo' (⟨j0, Sum.inr m0⟩, a0) % Dt.P j0 m0 = rho ((j0, m0), a0) ↔
      mo (⟨j0, Sum.inr m0⟩, a0) % Dt.P j0 m0 = x) :
    Dt.digOK rho mo' ↔ Dt.digOK (Function.update rho ((j0, m0), a0) x) mo := by
  unfold SignedChainData.digOK
  constructor
  · intro h j m a
    by_cases hk : ((j, m), a) = ((j0, m0), a0)
    · simp only [Prod.mk.injEq] at hk
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hk
      rw [Function.update_self]
      exact h2.1 (h _ _ _)
    · rw [Function.update_of_ne hk, ← h1 _ (inr_pair_ne_of_ne (Dt := Dt) hk)]
      exact h j m a
  · intro h j m a
    by_cases hk : ((j, m), a) = ((j0, m0), a0)
    · simp only [Prod.mk.injEq] at hk
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hk
      have h3 := h j m a
      rw [Function.update_self] at h3
      exact h2.2 h3
    · have h3 := h j m a
      rw [Function.update_of_ne hk] at h3
      rw [h1 _ (inr_pair_ne_of_ne (Dt := Dt) hk)]
      exact h3
private theorem one_add_mod_div_cases (a P : ℕ) (hP : 0 < P) :
    (a % P + 1 < P ∧ (1 + a) % P = a % P + 1 ∧ (1 + a) / P = a / P) ∨
    (a % P + 1 = P ∧ (1 + a) % P = 0 ∧ (1 + a) / P = a / P + 1) := by
  have ha := Nat.mod_add_div a P
  have hs := Nat.mod_lt a hP
  rcases Nat.lt_or_ge (a % P + 1) P with h | h
  · left
    have e : 1 + a = (a % P + 1) + P * (a / P) := by omega
    rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h, Nat.add_mul_div_left _ _ hP, Nat.div_eq_of_lt h,
      zero_add]
    exact ⟨h, rfl, rfl⟩
  · right
    have e : 1 + a = 0 + P * (a / P + 1) := by rw [Nat.mul_add]; omega
    rw [e, Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ hP]
    simp
    omega
private theorem mod_div_cases_of_sub_one (a P : ℕ) (hP : 0 < P) (ha : 1 ≤ a) :
    ((a - 1) % P + 1 < P ∧ a % P = (a - 1) % P + 1 ∧ a / P = (a - 1) / P) ∨
    ((a - 1) % P + 1 = P ∧ a % P = 0 ∧ a / P = (a - 1) / P + 1) := by
  have := one_add_mod_div_cases (a - 1) P hP
  rwa [Nat.add_sub_cancel' ha] at this
section Tau
variable (j0 : ZMod J) (m0 a0 : Fin r) (hP : 0 < Dt.P j0 m0) (rho : (ZMod J × Fin r) × Fin r → ℕ)
include hP
end Tau
end Formalism.MainNotions.PairMembershipBlocks
end
end

set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.PairMembershipBlocks
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords Formalism.MainNotions.G.GLWeightTheory
variable {p : ℕ} {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {r J : ℕ} (Dt : SignedChainData p O r J)
variable (j0 : ZMod J) (m0 a0 : Fin r) (hP : 0 < Dt.P j0 m0) (rho : (ZMod J × Fin r) × Fin r → ℕ)
include hP
namespace Formalism.MainNotions.PairMembershipBlocks
theorem _root_.solution (h : rho ((j0, m0), a0) + 1 < Dt.P j0 m0) (H : MvPolynomial (TL J Dt.nL r × Fin r) (KK O)) :
    Dt.Fdig rho (pderiv (⟨j0, Sum.inr m0⟩, a0) H) =
      ((rho ((j0, m0), a0) + 1 : ℕ) : KK O) • Dt.Fdig (Function.update rho ((j0, m0), a0) (rho ((j0, m0), a0) + 1)) H +
      ((Dt.P j0 m0 : ℕ) : KK O) • (X (Dt.liftVar (⟨j0, Sum.inr m0⟩, a0)) * pderiv (Dt.liftVar (⟨j0, Sum.inr m0⟩, a0))
        (Dt.Fdig (Function.update rho ((j0, m0), a0) (rho ((j0, m0), a0) + 1)) H)) := by
  refine MvPolynomial.induction_on' H (fun mo c => ?_) (fun p q hp hq => ?_)
  · have e1 : ∀ w : TL J Dt.nL r × Fin r, w ≠ ((⟨j0, Sum.inr m0⟩, a0) : TL J Dt.nL r × Fin r) →
        (mo - Finsupp.single ((⟨j0, Sum.inr m0⟩, a0) : TL J Dt.nL r × Fin r) 1 : TL J Dt.nL r × Fin r →₀ ℕ) w = mo w := by
      intro w hw
      simp [Finsupp.single_apply, Ne.symm hw]
    have hv1 : (mo - Finsupp.single ((⟨j0, Sum.inr m0⟩, a0) : TL J Dt.nL r × Fin r) 1 : TL J Dt.nL r × Fin r →₀ ℕ) ((⟨j0, Sum.inr m0⟩, a0) : TL J Dt.nL r × Fin r) = mo ((⟨j0, Sum.inr m0⟩, a0) : TL J Dt.nL r × Fin r) - 1 := by simp
    rw [pderiv_monomial, Fdig_mono, Fdig_mono]
    rcases Nat.eq_zero_or_pos (mo ((⟨j0, Sum.inr m0⟩, a0) : TL J Dt.nL r × Fin r)) with ha | ha
    · have hn' : ¬ Dt.digOK (Function.update rho ((j0, m0), a0) (rho ((j0, m0), a0) + 1)) mo := by
        intro hd
        have := hd j0 m0 a0
        rw [Function.update_self, ha, Nat.zero_mod] at this
        omega
      rw [if_neg hn', ha]
      simp
    · rcases mod_div_cases_of_sub_one (mo ((⟨j0, Sum.inr m0⟩, a0) : TL J Dt.nL r × Fin r)) (Dt.P j0 m0) hP ha with ⟨k1, k2, k3⟩ | ⟨k1, k2, k3⟩
      · have hd := digOK_iff_update_of_eq_off_inr Dt j0 m0 a0 rho (rho ((j0, m0), a0) + 1) mo _ e1 (by
          rw [hv1, k2]
          constructor <;> intro <;> omega)
        by_cases hd' : Dt.digOK (Function.update rho ((j0, m0), a0) (rho ((j0, m0), a0) + 1)) mo
        · have hk : mo ((⟨j0, Sum.inr m0⟩, a0) : TL J Dt.nL r × Fin r) % Dt.P j0 m0 = rho ((j0, m0), a0) + 1 := by
            have := hd' j0 m0 a0
            rwa [Function.update_self] at this
          have hL := liftMon_eq_add_single_of_eq_off Dt (mo - Finsupp.single ((⟨j0, Sum.inr m0⟩, a0) : TL J Dt.nL r × Fin r) 1) mo ((⟨j0, Sum.inr m0⟩, a0) : TL J Dt.nL r × Fin r) 0 (fun w hw => (e1 w hw).symm)
            (by rw [hv1, Pof_inr, k3, add_zero])
          rw [Finsupp.single_zero, add_zero] at hL
          rw [if_pos (hd.2 hd'), if_pos hd', pderiv_monomial, liftMon_apply_liftVar, Pof_inr, ← hL, X_mul_monomialPlaneCoefficients]
          have hc : ((rho ((j0, m0), a0) + 1 : ℕ) : KK O) + ((Dt.P j0 m0 : ℕ) : KK O) *
              ((mo ((⟨j0, Sum.inr m0⟩, a0) : TL J Dt.nL r × Fin r) / Dt.P j0 m0 : ℕ) : KK O) = ((mo ((⟨j0, Sum.inr m0⟩, a0) : TL J Dt.nL r × Fin r) : ℕ) : KK O) := by
            rw [← Nat.cast_mul, ← Nat.cast_add, ← hk, Nat.mod_add_div]
          rcases Nat.eq_zero_or_pos (mo ((⟨j0, Sum.inr m0⟩, a0) : TL J Dt.nL r × Fin r) / Dt.P j0 m0) with hq | hq
          · rw [hq] at hc ⊢
            simp only [Nat.cast_zero, mul_zero, map_zero, smul_zero, add_zero, smul_monomial] at hc ⊢
            rw [smul_eq_mul, ← hc, mul_comm]
          · have hLv : liftMon Dt mo (Dt.liftVar ((⟨j0, Sum.inr m0⟩, a0) : TL J Dt.nL r × Fin r)) = mo ((⟨j0, Sum.inr m0⟩, a0) : TL J Dt.nL r × Fin r) / Dt.P j0 m0 := by rw [liftMon_apply_liftVar, Pof_inr]
            have hs : Finsupp.single (Dt.liftVar ((⟨j0, Sum.inr m0⟩, a0) : TL J Dt.nL r × Fin r)) 1 + (liftMon Dt mo - Finsupp.single (Dt.liftVar ((⟨j0, Sum.inr m0⟩, a0) : TL J Dt.nL r × Fin r)) 1) = liftMon Dt mo := by
              ext w
              simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
              split_ifs with hw
              · subst hw
                omega
              · simp
            rw [hs, smul_monomial, smul_monomial, ← map_add, smul_eq_mul, smul_eq_mul, ← hc]
            congr 1
            ring
        · rw [if_neg (fun h' => hd' (hd.1 h')), if_neg hd']
          simp
      · have hn' : ¬ Dt.digOK (Function.update rho ((j0, m0), a0) (rho ((j0, m0), a0) + 1)) mo := by
          intro hd
          have := hd j0 m0 a0
          rw [Function.update_self, k2] at this
          omega
        have hn : ¬ Dt.digOK rho (mo - Finsupp.single ((⟨j0, Sum.inr m0⟩, a0) : TL J Dt.nL r × Fin r) 1) := by
          intro hd
          have := hd j0 m0 a0
          rw [hv1] at this
          omega
        rw [if_neg hn, if_neg hn']
        simp
  · simp only [map_add, Fdig_add, hp, hq, smul_add, mul_add]
    abel
end Formalism.MainNotions.PairMembershipBlocks
