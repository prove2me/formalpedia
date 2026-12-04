-- Prove2me | solution 1 for GlobalTheory.PerfdCompletion.exists_cycPerfd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T08:27:15.327491+00:00
-- url     : https://prove2.me/submissions/58182b9b-e016-4f51-8f03-e30acfb1f60f

import Mathlib
import Definitions.hex_11.hex_17.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PrismaticDieudonnePerfd_e5b6444a9195bfaf
import Definitions.hex_0c.hex_90.Def_ReciprocityTheory_DualLattices_ExistsPrimitiveRoot
import Definitions.hex_ff.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormalizedValuationPrimitiveRootPrimePowSubOne
import Definitions.hex_34.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdicCompletionQuotientKerEqStatement
import Definitions.hex_a0.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSMulRegularAdicCompletionStatement
import Definitions.hex_75.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PerfectoidTowerSurjectiveStatement
import Definitions.hex_81.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TiltUntiltDividesPowStatement
import Definitions.hex_26.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KerFontaineThetaEqSpanOfDistinguishedStatement
import Definitions.hex_13.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantCoeffXiEqRootSubOnePowStatement
import Definitions.hex_90.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCycPerfd
import Theorems.hex_96.hex_4d.Thm_GlobalTheory_PerfdCompletion_t_complete
import Theorems.hex_2d.hex_7d.Thm_GlobalTheory_PerfdCompletion_exists_pow_eq
import Theorems.hex_2f.hex_62.Thm_GlobalTheory_PerfdCompletion_dvd_of_dvd_pow
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_94.hex_66.Thm_GlobalTheory_PDivGroup_muLieGen_dlogT
import Theorems.hex_5e.hex_ce.Thm_GlobalTheory_PDivGroup_rigExtMap_id
import Theorems.hex_0a.hex_70.Thm_GlobalTheory_PDivGroup_rigExtMap_mk
import Theorems.hex_db.hex_61.Thm_GlobalTheory_PDivGroup_tateLevel_apply
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
import Theorems.hex_7a.hex_87.Thm_GlobalTheory_T_adic_completion_quotient_ker_eq
import Theorems.hex_08.hex_56.Thm_GlobalTheory_T_constantCoeff_xi_eq_root_sub_one_pow
import Theorems.hex_1d.hex_af.Thm_GlobalTheory_T_isSMulRegular_adicCompletion
import Theorems.hex_87.hex_8f.Thm_GlobalTheory_T_ker_fontaineTheta_eq_span_of_distinguished
import Theorems.hex_13.hex_f9.Thm_GlobalTheory_T_perfectoid_tower_surjective
import Theorems.hex_c7.hex_a3.Thm_GlobalTheory_T_tilt_untilt_divides_pow
import Theorems.hex_79.hex_1a.Thm_GlobalTheory_associated_primitiveRoot_sub_one_pow_totient_prime_pow
import Theorems.hex_4a.hex_3d.Thm_ReciprocityTheory_PGsh_IsPtDer_map_one
import Theorems.hex_40.hex_86.Thm_ReciprocityTheory_PGsh_coeff_ofRoots
import Theorems.hex_d8.hex_4e.Thm_ReciprocityTheory_PGsh_untilt_eq_of_coeff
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
import Theorems.hex_da.hex_ad.Thm_Reformulated_AutPerF_IsUnitBall_exists_pow_eq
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
attribute [local simp] GlobalTheory.AugCot.baseChangeAug_tmul
attribute [local simp] GlobalTheory.AugCot.baseChangeEquiv_tmul_d
attribute [local simp] GlobalTheory.AugCot.mvPolynomialBasis_apply
attribute [local simp] GlobalTheory.PDiv.digit_zero
attribute [local simp] GlobalTheory.PDiv.muChar_muT
attribute [local simp] GlobalTheory.PDivGroup.muLieGen_dlogT
attribute [local simp] GlobalTheory.PDivGroup.rigExtMap_id
attribute [local simp] GlobalTheory.PDivGroup.rigExtMap_mk
attribute [local simp] GlobalTheory.PDivGroup.tateLevel_apply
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
set_option autoImplicit false
noncomputable section
open Ideal WittVector
open GlobalTheory GlobalTheory.PerfdCompletion
namespace GlobalTheory.PerfdCompletion
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (A K : Type) [CommRing A] [IsDomain A] [IsIntegrallyClosed A] [Field K] [IsAlgClosed K] [CharZero K] [Algebra A K] [IsFractionRing A K], ¬ IsUnit (p : A) → ∀ ζ : ℕ → A, (∀ n, IsPrimitiveRoot (ζ n) (p ^ n)) → (∀ n, ζ (n + 1) ^ p = ζ n) → ∃ (S : GlobalTheory.Published.CycPerfd p) (e : AdicCompletion (Ideal.span {(p : A)}) A ≃+* S.R), ∀ n, GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta.zeta S.ε n = e (algebraMap A _ (ζ n)) := by
  intro p _ A K _ _ _ _ _ _ _ _ hpA ζ hζ hζs
  have hp0 : (p : A) ≠ 0 := by
    intro h
    have h' := congrArg (algebraMap A K) h
    rw [map_natCast, map_zero, Nat.cast_eq_zero] at h'
    exact (Fact.out : p.Prime).ne_zero h'
  have hreg : IsSMulRegular A (p : A) := fun x y h => mul_left_cancel₀ hp0 h
  obtain ⟨hsurj, hker⟩ := GlobalTheory.T.adic_completion_quotient_ker_eq p A hreg
  set R := AdicCompletion (span {(p : A)}) A
  set φ := (Ideal.Quotient.mk (span {(p : R)})).comp (algebraMap A R) with hφ
  have hnu : ¬IsUnit (p : R) := by
    intro h
    have h1 : IsUnit (Ideal.Quotient.mk (span {(p : R)}) (p : R)) := h.map _
    rw [Ideal.Quotient.eq_zero_iff_mem.2 (mem_span_singleton_self _), isUnit_zero_iff] at h1
    have h2 : (1 : A) ∈ RingHom.ker φ := by
      rw [RingHom.mem_ker, map_one]; exact h1.symm
    rw [hker, mem_span_singleton] at h2
    exact hpA (isUnit_of_dvd_one h2)
  haveI : Fact ¬IsUnit (p : R) := ⟨hnu⟩
  haveI : IsAdicComplete (span {(p : R)}) R := t_complete p A
  set z : ℕ → R := fun n => algebraMap A R (ζ n) with hzdef
  have hz : ∀ n, z (n + 1) ^ p = z n := fun n => by simp only [hzdef, ← map_pow, hζs]
  set ε : PreTilt R p := ReciprocityTheory.PGsh.ofRoots z hz with hεdef
  have hroot : (GlobalTheory.Sandwich.root : PreTilt R p → PreTilt R p) =
      ⇑(_root_.frobeniusEquiv (PreTilt R p) p).symm := rfl
  have hzeta : ∀ n, GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta.zeta ε n = z n := by
    intro n
    have := ReciprocityTheory.PGsh.untilt_eq_of_coeff (GlobalTheory.Sandwich.root^[n] ε) (fun k => z (n + k))
      (fun k => hz (n + k)) (fun k => by
        rw [hroot, ← PreTilt.coeff_def, PreTilt.coeff_iterate_frobeniusEquiv_symm, PreTilt.coeff_def,
          ReciprocityTheory.PGsh.coeff_ofRoots, add_comm])
    simpa [GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta.zeta] using this
  have hzeta0 : GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta.zeta ε 0 = 1 := by
    rw [hzeta 0, hzdef]
    have h1 : ζ 0 = 1 := by simpa using (hζ 0)
    simp [h1]
  have hfrob : Function.Surjective (_root_.frobenius (ModP R p) p) := by
    intro c
    obtain ⟨x, rfl⟩ := hsurj c
    obtain ⟨y, hy⟩ := exists_pow_eq K x (Fact.out : p.Prime).pos
    exact ⟨φ y, by rw [frobenius_def, ← map_pow, hy]⟩

  have hroots : ∀ x : A, ∃ y : A, y ^ p = x := fun x => exists_pow_eq K x (Fact.out : p.Prime).pos
  choose r hr using hroots
  let π : ℕ → A := fun n => Nat.rec (p : A) (fun _ y => r y) n
  have hπs : ∀ n, π (n + 1) ^ p = π n := fun n => hr _
  have hπpow : ∀ n, π n ^ (p ^ n) = p := by
    intro n
    induction n with
    | zero => simp [π]
    | succ n ih => rw [pow_succ', pow_mul, hπs, ih]
  have hπ0 : ∀ n, π n ≠ 0 := fun n h => hp0 (by rw [← hπpow n, h, zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)])
  have hdiv : ∀ (n : ℕ) (x : A), (p : A) ∣ x ^ (p ^ n) → π n ∣ x := fun n x h =>
    dvd_of_dvd_pow K (pow_pos (Fact.out : p.Prime).pos n) (hπpow n) (hπ0 n) h
  obtain ⟨pflat, hpf, hpdiv⟩ := GlobalTheory.T.perfectoid_tower_surjective p A R (algebraMap A R) hp0 hsurj hker π rfl hπs hdiv
  have hregR := GlobalTheory.T.isSMulRegular_adicCompletion p A hreg

  set f : PreTilt R p := (_root_.frobeniusEquiv (PreTilt R p) p).symm (GlobalTheory.Sandwich.root ε) with hf
  have hfp : f ^ p = GlobalTheory.Sandwich.root ε := frobeniusEquiv_symm_pow_p (PreTilt R p) p _
  have hfu : PreTilt.untilt f = z 2 := by
    rw [← hzeta 2]
    simp [GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta.zeta, hf, hroot]
  have hass : Associated ((PreTilt.untilt f - 1) ^ (p * (p - 1))) (p : R) := by
    have h := GlobalTheory.associated_primitiveRoot_sub_one_pow_totient_prime_pow (k := 1)
      (Fact.out : p.Prime) (hζ 2)
    rw [Nat.totient_prime_pow_succ (Fact.out : p.Prime), pow_one] at h
    have h2 := h.map (algebraMap A R)
    rw [map_pow, map_sub, map_one, map_natCast] at h2
    rw [hfu]; exact h2
  have hdivξ : ∀ c : PreTilt R p, PreTilt.coeff 0 c = 0 → WittVector.constantCoeff (GlobalTheory.Sandwich.xi ε) ∣ c := by
    intro c hc
    rw [GlobalTheory.T.constantCoeff_xi_eq_root_sub_one_pow, ← hfp]
    exact GlobalTheory.T.tilt_untilt_divides_pow p R hregR pflat f hpf hpdiv hass c hc
  have hθξ : fontaineTheta R p (GlobalTheory.Sandwich.xi ε) = 0 := by
    have h1 : PreTilt.untilt (GlobalTheory.Sandwich.root ε) = z 1 := by
      rw [← hzeta 1]; rfl
    rw [GlobalTheory.Sandwich.xi, map_sum]
    simp only [map_pow, fontaineTheta_teichmuller, h1]
    have h2 : ∑ i ∈ Finset.range p, z 1 ^ i = algebraMap A R (∑ i ∈ Finset.range p, ζ 1 ^ i) := by
      simp [hzdef]
    have h3 : ∑ i ∈ Finset.range p, ζ 1 ^ i = 0 := by
      have := (hζ 1).geom_sum_eq_zero (by simpa using (Fact.out : p.Prime).one_lt)
      simpa using this
    rw [h2, h3, map_zero]
  refine ⟨⟨R, hregR, ε, hzeta0, surjective_fontaineTheta hfrob,
    GlobalTheory.T.ker_fontaineTheta_eq_span_of_distinguished p R hregR _ hθξ hdivξ⟩, RingEquiv.refl _, fun n => ?_⟩
  exact hzeta n
end GlobalTheory.PerfdCompletion
