-- Prove2me | solution 1 for Formalism.IndefR.Fin.idemAt_split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T00:20:21.401958+00:00
-- url     : https://prove2.me/submissions/158619b7-de46-4c13-adb5-f3eac1ef2c93

import Definitions.hex_05.hex_22.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_IdemOrth
import Definitions.hex_f3.hex_53.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_PsiTrCoreApprox
import Definitions.hex_f6.hex_ab.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_DecompositionAlmostEverywhere
import Definitions.hex_1e.hex_4f.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_IdemSplit
import Theorems.hex_ae.hex_0d.Thm_Formalism_IndefR_Fin_star_sqrt
import Theorems.hex_b1.hex_ca.Thm_Formalism_IndefR_Fin_sqrt_sq
import Theorems.hex_0d.hex_80.Thm_Formalism_IndefR_Fin_idemAt_ne_zero
import Theorems.hex_3a.hex_62.Thm_Formalism_IndefR_Fin_idemAt_int
import Theorems.hex_24.hex_9d.Thm_Formalism_IndefR_Fin_two_mul_eq_zero
import Theorems.hex_7c.hex_57.Thm_Formalism_IndefR_Fin_fixed_AE
import Theorems.hex_ab.hex_1e.Thm_Formalism_IndefR_Fin_adjoin_top_of
import Theorems.hex_cf.hex_48.Thm_Formalism_IndefR_Fin_approx_int
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3b.hex_56.Thm_Formalism_IndefR_Fin_algebraMap_adic_eq
import Theorems.hex_60.hex_57.Thm_Formalism_IndefR_Fin_below_of_idemAt
import Theorems.hex_27.hex_8f.Thm_Formalism_IndefR_Fin_cA_cA
import Theorems.hex_b9.hex_61.Thm_Formalism_IndefR_Fin_cA_incA
import Theorems.hex_06.hex_2c.Thm_Formalism_IndefR_Fin_cA_phiE
import Theorems.hex_17.hex_3f.Thm_Formalism_IndefR_Fin_coe_starO
import Theorems.hex_bf.hex_87.Thm_Formalism_IndefR_Fin_compV_int
import Theorems.hex_4f.hex_2b.Thm_Formalism_IndefR_Fin_compV_phiE
import Theorems.hex_21.hex_13.Thm_Formalism_IndefR_Fin_emb_exists
import Theorems.hex_00.hex_fa.Thm_Formalism_IndefR_Fin_finPart_cA
import Theorems.hex_f8.hex_c8.Thm_Formalism_IndefR_Fin_finPart_phiE
import Theorems.hex_f8.hex_46.Thm_Formalism_IndefR_Fin_incA_alg
import Theorems.hex_29.hex_77.Thm_Formalism_IndefR_Fin_intAE_mul
import Theorems.hex_cf.hex_55.Thm_Formalism_IndefR_Fin_mul_e_of
import Theorems.hex_b9.hex_6a.Thm_Formalism_IndefR_Fin_phiE_add
import Theorems.hex_f0.hex_32.Thm_Formalism_IndefR_Fin_phiE_mul
import Theorems.hex_70.hex_13.Thm_Formalism_IndefR_Fin_phiE_smul
import Theorems.hex_b9.hex_ac.Thm_Formalism_IndefR_Fin_phiE_zero
import Theorems.hex_f7.hex_44.Thm_Formalism_IndefR_Fin_sA_one_mul
import Theorems.hex_77.hex_da.Thm_Formalism_IndefR_Fin_sglV_int
import Theorems.hex_09.hex_b1.Thm_Formalism_L2_Theta_cA_cA
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_5e.hex_db.Thm_Formalism_MainNotions_UnusedSlot33_HK_b_ne_zero
import Theorems.hex_4a.hex_de.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
import Theorems.hex_23.hex_10.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
import Theorems.hex_5e.hex_7e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
import Theorems.hex_cd.hex_a5.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
import Theorems.hex_b6.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
import Theorems.hex_69.hex_0e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
import Theorems.hex_71.hex_6c.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
import Theorems.hex_b7.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
import Theorems.hex_e9.hex_ef.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
import Theorems.hex_3c.hex_4d.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
import Theorems.hex_a7.hex_79.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
import Theorems.hex_a4.hex_c4.Thm_Reformulated_AutPerF_AinfInv_algebraMap_injective
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_81.hex_85.Thm_Reformulated_AutPerF_BcrisPlus_algebraMap_injective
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
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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



set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta IsDedekindDomain NumberField Polynomial
open scoped TensorProduct
set_option synthInstance.maxHeartbeats 160000
open Formalism Formalism.IndefR Formalism.IndefR.Fin
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
set_option maxHeartbeats 1000000
namespace Formalism.IndefR.Fin
theorem _root_.solution {P : HeightOneSpectrum (𝓞 D.host.E)} {e : AE D} (he : Formalism.L2.NTheta.IsIdemAt e P) :
    ¬ Lev.IsConjPl (D := D) P P := by
  intro hc
  obtain ⟨w, hw⟩ : ∃ w, w = belowPl P := ⟨_, rfl⟩
  have hs := below_of_idemAt he
  rw [← hw] at hs
  have h1 := he.1.1
  have h2 := he.1.2.1
  have hint := idemAt_int he
  have heps : e * phiE w 1 = e := by rw [← hs, mul_add, h1, h2, add_zero]
  have hcc : cA D e * cA D e = cA D e := by rw [← map_mul, h1]

  obtain ⟨u, hu0⟩ : ∃ u : AE D, u = incA D D.host.sqrtMinusD := ⟨_, rfl⟩
  have hadj0 : star D.host.sqrtMinusD ≠ D.host.sqrtMinusD := by
    rw [star_sqrt]; intro h
    have : D.host.sqrtMinusD = 0 := by linear_combination -h / 2
    exact Formalism.MainNotions.UnusedSlot33.HK.b_ne_zero D.host this
  have ht0 : algebraMap D.host.F D.host.E 0 = D.host.sqrtMinusD + star D.host.sqrtMinusD := by rw [star_sqrt]; simp
  have hN0 : algebraMap D.host.F D.host.E (D.host.d : D.host.F) = D.host.sqrtMinusD * star D.host.sqrtMinusD := by
    rw [star_sqrt, mul_neg, sqrt_sq, neg_neg, map_natCast]
  have hadj := adjoin_top_of D.host.sqrtMinusD 0 (D.host.d : D.host.F) ht0 hN0 hadj0
  have hinj : Function.Injective (algebraMap (AF D.host.F) (AE D)) := by
    intro x y h
    apply Algebra.TensorProduct.includeLeft_injective (R := D.host.F) (S := D.host.F) (A := AF D.host.F)
      (B := D.host.E) (FaithfulSMul.algebraMap_injective D.host.F D.host.E)
    rw [Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self,
      RingHom.id_apply, RingHom.id_apply] at h
    exact h
  obtain ⟨a, ha0⟩ : ∃ a : AE D, a = e - cA D e := ⟨_, rfl⟩
  have hca : cA D a = -a := by rw [ha0, map_sub, cA_cA]; ring
  have hcu : cA D u = -u := by rw [hu0, cA_incA, star_sqrt, map_neg]
  obtain ⟨r, hr⟩ := fixed_AE hadj (z := a * u) (by rw [map_mul, hca, hcu]; ring)
  have haa : a * a = phiE w 1 := by
    rw [ha0, ← hs]; linear_combination h1 + hcc - 2 * h2
  have hu2 : u * u = algebraMap D.host.F (AE D) (-(D.host.d : D.host.F)) := by
    rw [hu0, ← map_mul, sqrt_sq, show -(D.host.d : D.host.E) = algebraMap D.host.F D.host.E (-(D.host.d : D.host.F)) by simp,
      incA_alg]
  have hceps : cA D e * phiE w 1 = cA D e := by
    have := congrArg (cA D) heps; rwa [map_mul, cA_phiE] at this
  have haeps : a * phiE w 1 = a := by rw [ha0, sub_mul, heps, hceps]
  have hrr : r * r = sA w (algebraMap D.host.F (w.adicCompletion D.host.F) (-(D.host.d : D.host.F)) * 1) := by
    apply hinj
    calc algebraMap (AF D.host.F) (AE D) (r * r) = (a * u) * (a * u) := by rw [map_mul, ← hr]
      _ = (a * a) * (u * u) := by ring
      _ = algebraMap D.host.F (AE D) (-(D.host.d : D.host.F)) * phiE w 1 := by rw [haa, hu2]; ring
      _ = phiE w (algebraMap D.host.F (w.adicCompletion D.host.F) (-(D.host.d : D.host.F)) * 1) := phiE_smul w _ 1
  obtain ⟨s, hsdef⟩ : ∃ s, s = evalV D.host.F w (sndA D.host.F r) := ⟨_, rfl⟩
  have hss : s * s = algebraMap D.host.F (w.adicCompletion D.host.F) (-(D.host.d : D.host.F)) := by
    have := congrArg (fun x : AF D.host.F => evalV D.host.F w (sndA D.host.F x)) hrr
    simp only [map_mul, mul_one] at this
    rw [hsdef]; exact this.trans (sglV_same w _)
  have hrs : r = sA w s := by
    have h : algebraMap (AF D.host.F) (AE D) r = algebraMap (AF D.host.F) (AE D) (sA w 1 * r) := by
      rw [map_mul, ← hr]
      show a * u = phiE w 1 * (a * u)
      rw [← mul_assoc, mul_comm (phiE w 1) a, haeps]
    rw [hinj h, sA_one_mul, hsdef]
  have hroot : s ^ 2 - ((0 : D.host.F) : w.adicCompletion D.host.F) * s +
      ((D.host.d : D.host.F) : w.adicCompletion D.host.F) = 0 := by
    rw [← algebraMap_adic_eq, ← algebraMap_adic_eq, map_zero, sq, hss, map_neg]; ring
  obtain ⟨ι, hι, -⟩ := emb_exists w D.host.sqrtMinusD 0 (D.host.d : D.host.F) ht0 hN0 hadj0 s hroot
  have hau : (e - cA D e) * u = phiE w s := by rw [← ha0, hr, hrs]; rfl
  have heu : e * u = e * phiE w s := by
    have h2' : (2 : AE D) * (e * u - e * phiE w s) = 0 := by
      linear_combination (-2 * u) * h1 + (2 * u) * h2 + (2 * e) * hau
    exact sub_eq_zero.1 (two_mul_eq_zero h2')
  have hid : ∀ y : D.host.E, e * incA D y = e * phiE w (ι y) := by
    intro y
    have hy : y ∈ Algebra.adjoin D.host.F {D.host.sqrtMinusD} := by rw [hadj]; exact Algebra.mem_top
    induction hy using Algebra.adjoin_induction with
    | mem x hx =>
      rw [Set.mem_singleton_iff] at hx; subst hx
      rw [← hu0, hι]; exact heu
    | algebraMap f =>
      rw [incA_alg, AlgHom.commutes]
      calc e * algebraMap D.host.F (AE D) f = (e * phiE w 1) * algebraMap D.host.F (AE D) f := by rw [heps]
        _ = e * phiE w (algebraMap D.host.F (w.adicCompletion D.host.F) f * 1) := by
          rw [mul_assoc, mul_comm (phiE w 1), phiE_smul]
        _ = _ := by rw [mul_one]
    | add x y _ _ hx hy => rw [map_add, mul_add, hx, hy, map_add, phiE_add, mul_add]
    | mul x y _ _ hx hy =>
      calc e * incA D (x * y) = (e * incA D x) * incA D y := by rw [map_mul, mul_assoc]
        _ = (e * phiE w (ι x)) * incA D y := by rw [hx]
        _ = (e * incA D y) * phiE w (ι x) := by ring
        _ = (e * phiE w (ι y)) * phiE w (ι x) := by rw [hy]
        _ = e * phiE w (ι (x * y)) := by rw [map_mul ι, phiE_mul]; ring
  have hz := mul_e_of w e ι hid heps
  have hk : compV w ι (finPart D e) = 1 := by
    have hee := hz e
    rw [h1] at hee
    have hk2 : compV w ι (finPart D e) = compV w ι (finPart D e) * compV w ι (finPart D e) := by
      have := congrArg (fun x => compV w ι (finPart D x)) hee
      simp only [map_mul, compV_phiE] at this
      exact this
    rcases mul_eq_zero.1 (show compV w ι (finPart D e) * (compV w ι (finPart D e) - 1) = 0 by
      linear_combination -hk2) with h0 | h0
    · exfalso; apply idemAt_ne_zero he
      rw [hee, h0, phiE_zero, mul_zero]
    · linear_combination h0
  have hkc : compV w ι (finPart D (cA D e)) = 0 := by
    have := congrArg (fun x => compV w ι (finPart D x)) hs
    simp only [map_add, compV_phiE, hk] at this
    linear_combination this
  have hP_iff : ∀ x : 𝓞 D.host.E, x ≠ 0 → (x ∈ P.asIdeal ↔ Valued.v (ι (x : D.host.E)) < 1) := by
    intro x hx0
    have hxE : (x : D.host.E) ≠ 0 := by exact_mod_cast hx0
    have hιx : ι (x : D.host.E) ≠ 0 := (map_ne_zero ι).2 hxE
    have hne : Valued.v (ι (x : D.host.E)) ≠ 0 := (Valuation.ne_zero_iff _).2 hιx
    rw [he.2 x hx0, hid, map_inv₀]
    constructor
    · intro hn
      by_contra hge
      push Not at hge
      apply hn
      have hc1 : Valued.v (ι (x : D.host.E))⁻¹ ≤ 1 := by
        rw [map_inv₀]; exact inv_le_one_of_one_le₀ hge
      rw [map_mul, finPart_phiE]
      exact intAE_mul hint (AddSubgroup.subset_closure ⟨sglV w (ι (x : D.host.E))⁻¹,
        sglV_int w ((HeightOneSpectrum.mem_adicCompletionIntegers _ _ w).2 hc1), 1, by simp⟩)
    · intro hlt hmem
      have h1' := compV_int w ι hmem
      rw [map_mul, map_mul, hk, one_mul, compV_phiE, map_inv₀] at h1'
      have h5 := mul_le_mul' h1' (le_refl (Valued.v (ι (x : D.host.E))))
      rw [inv_mul_cancel₀ hne, one_mul] at h5
      exact absurd hlt (not_lt.2 h5)
  obtain ⟨y, hy1, hy2⟩ := approx_int w ι hint
  rw [hk, ← finPart_cA, hkc, zero_sub, Valuation.map_neg] at *
  have hyv : Valued.v (ι (y : D.host.E)) = 1 := by
    have : Valued.v (1 - ι (y : D.host.E)) < Valued.v (1 : w.adicCompletion D.host.F) := by rw [Valuation.map_one]; exact hy1
    have h' := Valuation.map_sub_eq_of_lt_left (Valued.v) this
    rw [Valuation.map_one] at h'
    rw [← h', sub_sub_cancel]
  have hy0 : y ≠ 0 := by
    intro h; rw [h] at hyv; simp at hyv
  have hsy0 : starO y ≠ 0 := by
    intro h; apply hy0
    apply FaithfulSMul.algebraMap_injective (𝓞 D.host.E) D.host.E
    have : star ((y : 𝓞 D.host.E) : D.host.E) = 0 := congrArg (fun z : 𝓞 D.host.E => (z : D.host.E)) h
    simpa using this
  have hsP : starO y ∈ P.asIdeal := (hP_iff (starO y) hsy0).2 hy2
  obtain ⟨c, hcP, hce⟩ := hc _ hsP
  have : c = y := by
    apply FaithfulSMul.algebraMap_injective (𝓞 D.host.E) D.host.E
    show (c : D.host.E) = y
    rw [hce, coe_starO, star_star]
  rw [this] at hcP
  have := (hP_iff y hy0).1 hcP
  rw [hyv] at this
  exact lt_irrefl _ this
end Formalism.IndefR.Fin
