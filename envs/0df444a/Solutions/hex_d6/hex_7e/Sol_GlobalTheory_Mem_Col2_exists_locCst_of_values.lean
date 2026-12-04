-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.exists_locCst_of_values
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T05:29:28.661491+00:00
-- url     : https://prove2.me/submissions/255f35a3-f49c-45e5-8ff5-431eacf0a26d

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_ac.hex_55.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PredMemGamRanks
import Definitions.hex_53.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RationalFractionsRepresentPrimeNormQuotient
import Definitions.hex_55.hex_44.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExpNegOneLtOne
import Definitions.hex_00.hex_34.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntegralDivUniformizerOfRedZero
import Definitions.hex_b1.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TameHeckeCharLocalEqInvTypeCharacter
import Theorems.hex_d7.hex_87.Thm_GlobalTheory_Mem_Col2_reduction_eq_zero_of_integral_div_absNorm
import Theorems.hex_ab.hex_5c.Thm_GlobalTheory_Mem_Col2_exists_int_sub_div
import Theorems.hex_e3.hex_3c.Thm_GlobalTheory_Mem_Col2_exists_root_exp
import Theorems.hex_f8.hex_9e.Thm_GlobalTheory_Mem_Col2_exists_psi
import Theorems.hex_ee.hex_24.Thm_GlobalTheory_Mem_Col2_exists_root_vGs
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_20.hex_bf.Thm_Formalism_L2_Col_MapsI_mul
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_52.hex_44.Thm_GlobalTheory_Mem_Chr_HChar_IsUnitary_mul
import Theorems.hex_61.hex_23.Thm_GlobalTheory_Mem_Chr_HChar_LevelLe_mul
import Theorems.hex_f8.hex_ed.Thm_GlobalTheory_Mem_Chr_HChar_ResEta_mul
import Theorems.hex_89.hex_51.Thm_GlobalTheory_Mem_Chr_HChar_TrivOn_mul
import Theorems.hex_ee.hex_fe.Thm_GlobalTheory_Mem_Chr_HChar_UnrAt_mul
import Theorems.hex_ad.hex_76.Thm_GlobalTheory_Proof_NormalFormAtPrime_qOf_ne_zero
import Theorems.hex_89.hex_80.Thm_GlobalTheory_Proof_rationalFractions_represent_primeNormQuotient_intAt_int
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
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.Frame.iso_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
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
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV
open GlobalTheory.IndefiniteRowSideFullHecke.SourceLatticeInvariance (DegOneUnram)
variable {X : Fields} {Pr : Primes X} {R : Ranks}
open Classical
namespace GlobalTheory.Mem.Col2
theorem _root_.solution (Ch : Chars X Pr R.m) (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ}
    (mu : Tup X.F X.E X.K S) (G : ChGlob X R.m) (hdeg : ∀ P : rowSG Pr sel mu, DegOneUnram P.1)
    (hW : Ch.WeilTied G.σ₀ G.xi0) (hxi : XiUnitAt (rowSG Pr sel mu) G.xi0)
    (hval : ∀ (j : Fin R.m), ∀ P ∈ Pr.vGs, ∀ qu : X.Eˣ, (qu : X.E) = (qOf P : X.E) →
      ∃ k : X.K, G.σ₀ k = (((G.mu0 j).locK P qu : ℂˣ) : ℂ))
    (M A B Dq : ℕ) (hM : 1 ≤ M) (hA : M ≤ A) (hB : M ≤ B) (hD : 1 ≤ Dq) (sharp : Bool)
    (hsq : ∀ P : rowSG Pr sel mu, ∃ s : X.K, s ^ 2 = (qOf P.1 : X.K))
    (hroot : ∀ P : rowSG Pr sel mu, P.1 ∉ Pr.vGs → ∃ ζ : X.K, IsPrimitiveRoot ζ (qOf P.1 ^ Dq)) :
    ∃ cst : LocCst X (rowSG Pr sel mu), cst.Ok ∧ cst.WeilTied G.σ₀ G.xi0 ∧ cst.sharp = sharp ∧
      cst.M = M ∧ cst.A = A ∧ cst.B = B ∧
      (∀ (i : ℕ) (h : i < R.m) (P : rowSG Pr sel mu), P.1 ∉ Pr.vGs →
        cst.muq (i + 1) P = (((Ch.muVal ⟨i, h⟩ P.1)⁻¹ * (qValC (mu : Chr X.F X.E X.K) P.1)⁻¹ : X.Kˣ) : X.K)) ∧
      (∀ (i : ℕ) (h : i < R.m) (P : rowSG Pr sel mu), P.1 ∈ Pr.vGs → ∀ qu : X.Eˣ, (qu : X.E) = (qOf P.1 : X.E) →
        G.σ₀ (cst.muq (i + 1) P) =
          (((G.mu0 ⟨i, h⟩).locK P.1 qu : ℂˣ) : ℂ)⁻¹ * G.σ₀ ((((qValC (mu : Chr X.F X.E X.K) P.1)⁻¹ : X.Kˣ)) : X.K)) ∧
      (∀ (P : rowSG Pr sel mu) (a : X.E), P.1 ∈ Pr.vGs → IntAt P.1 a →
        cst.psi P (a / (qOf P.1 : X.E)) = psi0P Ch P.1 (redP P.1 a)) ∧
      (∀ P : rowSG Pr sel mu, P.1 ∈ Pr.vGs → cst.D P = 1) ∧
      (∀ P : rowSG Pr sel mu, P.1 ∉ Pr.vGs → cst.D P = Dq) := by
  let D : rowSG Pr sel mu → ℕ := fun P => if P.1 ∈ Pr.vGs then 1 else Dq
  have hD1 : ∀ P, 1 ≤ D P := fun P => by
    simp only [D]
    split_ifs
    exacts [le_rfl, hD]
  have hω : ∀ P : rowSG Pr sel mu, ∃ ω : X.K,
      G.σ₀ ω = Complex.exp (2 * Real.pi * Complex.I / ((qOf P.1 ^ D P : ℕ) : ℂ)) := fun P => by
    simp only [D]
    split_ifs with h
    · exact exists_root_vGs hW ⟨P.1, h⟩ (hxi P).2
    · obtain ⟨ζ, hζ⟩ := hroot P h
      exact exists_root_exp G.σ₀ (pow_ne_zero _ (hdeg P).1.ne_zero) hζ
  choose ω hω using hω
  choose ψ hadd hint hne htie using fun P : rowSG Pr sel mu =>
    exists_psi G.σ₀ (hdeg P) (hD1 P) (hxi P).1 (hxi P).2 (hω P)
  choose sq hsq using hsq
  have hq : ∀ P : HeightOneSpectrum (𝓞 X.E), (qOf P : X.E) ≠ 0 := GlobalTheory.Proof.NormalFormAtPrime.qOf_ne_zero
  choose k hk using fun (j : Fin R.m) (P : HeightOneSpectrum (𝓞 X.E)) (h : P ∈ Pr.vGs) =>
    hval j P h (Units.mk0 _ (hq P)) rfl
  refine ⟨⟨ψ, D, sq, fun j P => if h : j - 1 < R.m then
      (if hP : P.1 ∈ Pr.vGs then (k ⟨j - 1, h⟩ P.1 hP)⁻¹ * (((qValC (mu : Chr X.F X.E X.K) P.1)⁻¹ : X.Kˣ) : X.K)
      else (((Ch.muVal ⟨j - 1, h⟩ P.1)⁻¹ * (qValC (mu : Chr X.F X.E X.K) P.1)⁻¹ : X.Kˣ) : X.K)) else 1, A, B, M, sharp⟩,
    ⟨hadd, hint, hne, hD1, hsq, hM, hA, hB, hM.trans hB⟩, fun P a b _ hb => htie P a b hb, rfl, rfl, rfl, rfl,
    fun i hi P hP => ?_, fun i hi P hP qu hqu => ?_, fun P a hP ha => ?_, fun P hP => if_pos hP, fun P hP => if_neg hP⟩
  · have hi' : i + 1 - 1 < R.m := hi
    simp only [dif_pos hi', dif_neg hP]
    rfl
  · obtain rfl : qu = Units.mk0 _ (hq P.1) := Units.ext hqu
    have hi' : i + 1 - 1 < R.m := hi
    simp only [dif_pos hi', dif_pos hP]
    rw [map_mul, map_inv₀, hk]
    rfl
  · have hDP : D P = 1 := if_pos hP
    have h1 : IntAt P.1 ((qOf P.1 : X.E) ^ D P * (a / (qOf P.1 : X.E))) := by
      rw [hDP, pow_one, mul_div_cancel₀ _ (hq P.1)]
      exact ha
    obtain ⟨b, hb⟩ := exists_int_sub_div (hdeg P) _ (hxi P).1 h1
    have h2 := htie P _ b hb
    rw [hDP, pow_one] at hb h2
    have h3 : redP P.1 (G.xi0 * a + ((-b : ℤ) : X.E)) = 0 := by
      apply reduction_eq_zero_of_integral_div_absNorm
      convert hb using 1
      push_cast
      ring
    have h4 : redP P.1 ((-b : ℤ) : X.E) = ((-b : ℤ) : 𝓞 X.E ⧸ P.1.asIdeal) := by
      have := reduction_coe P.1 ((-b : ℤ) : 𝓞 X.E)
      rwa [map_intCast, map_intCast] at this
    rw [reduction_add ((hxi P).1.mul ha) (GlobalTheory.Proof.rationalFractions_represent_primeNormQuotient.intAt_int _ _), reduction_mul (hxi P).1 ha, h4, Int.cast_neg,
      add_neg_eq_zero] at h3
    apply G.σ₀.injective
    change G.σ₀ (ψ P _) = _
    rw [h2, psi0P, dif_pos hP]
    exact (hW ⟨P.1, hP⟩ _ b h3).symm
end GlobalTheory.Mem.Col2
