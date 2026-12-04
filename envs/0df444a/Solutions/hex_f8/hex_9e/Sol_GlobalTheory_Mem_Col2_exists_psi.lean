-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.exists_psi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T22:56:16.925486+00:00
-- url     : https://prove2.me/submissions/5559b9d4-7424-4a80-b7c9-337bbfeb6fc9

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_ac.hex_55.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PredMemGamRanks
import Definitions.hex_53.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RationalFractionsRepresentPrimeNormQuotient
import Definitions.hex_55.hex_44.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExpNegOneLtOne
import Definitions.hex_00.hex_34.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntegralDivUniformizerOfRedZero
import Definitions.hex_b1.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TameHeckeCharLocalEqInvTypeCharacter
import Theorems.hex_d7.hex_87.Thm_GlobalTheory_Mem_Col2_reduction_eq_zero_of_integral_div_absNorm
import Theorems.hex_ab.hex_5c.Thm_GlobalTheory_Mem_Col2_exists_int_sub_div
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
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
import Theorems.hex_a6.hex_4f.Thm_GlobalTheory_Proof_rationalFractions_represent_primeNormQuotient_q_pow_dvd_of_intAt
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
variable {E K : Type} [Field E] [NumberField E] [Field K]
namespace GlobalTheory.Mem.Col2
theorem _root_.solution (σ : K →+* ℂ) {P : HeightOneSpectrum (𝓞 E)} (hP : DegOneUnram P) {D : ℕ} (hD : 1 ≤ D) {xi : E}
    (hxi : IntAt P xi) (hxi' : redP P xi ≠ 0) {ω : K}
    (hω : σ ω = Complex.exp (2 * Real.pi * Complex.I / ((qOf P ^ D : ℕ) : ℂ))) :
    ∃ ψ : E → K,
      (∀ x y : E, IntAt P ((qOf P : E) ^ D * x) → IntAt P ((qOf P : E) ^ D * y) → ψ (x + y) = ψ x * ψ y) ∧
      (∀ x : E, IntAt P x → ψ x = 1) ∧ ψ ((qOf P : E)⁻¹) ≠ 1 ∧
      ∀ (a : E) (b : ℤ), IntAt P (xi * a - (b : E) / (qOf P : E) ^ D) →
        σ (ψ a) = Complex.exp (2 * Real.pi * Complex.I * b / (qOf P : ℂ) ^ D) := by
  classical
  have hq := GlobalTheory.Proof.NormalFormAtPrime.qOf_ne_zero P
  have hn : qOf P ^ D ≠ 0 := pow_ne_zero _ hP.1.ne_zero
  have hprim : IsPrimitiveRoot ω (qOf P ^ D) :=
    IsPrimitiveRoot.of_map_of_injective (f := σ) (hω ▸ Complex.isPrimitiveRoot_exp _ hn) σ.injective
  have hω0 : ω ≠ 0 := hprim.ne_zero hn
  let ψ : E → K := fun a => if h : ∃ b : ℤ, IntAt P (xi * a - (b : E) / (qOf P : E) ^ D) then ω ^ h.choose else 1
  have key : ∀ (a : E) (b : ℤ), IntAt P (xi * a - (b : E) / (qOf P : E) ^ D) → ψ a = ω ^ b := by
    intro a b hb
    have hex : ∃ b : ℤ, IntAt P (xi * a - (b : E) / (qOf P : E) ^ D) := ⟨b, hb⟩
    have h1 := hex.choose_spec
    simp only [ψ, dif_pos hex]
    generalize hex.choose = c at h1
    have h2 : IntAt P (((qOf P : E) ^ D)⁻¹ * ((c - b : ℤ) : E)) := by
      convert hb.add (GlobalTheory.IndefiniteRowSideFullHecke.SourceLatticeInvariance.intAt_neg h1) using 1
      push_cast
      field_simp
      ring
    have h3 := GlobalTheory.Proof.rationalFractions_represent_primeNormQuotient.q_pow_dvd_of_intAt hP D h2
    have h4 : ω ^ (c - b) = 1 := (hprim.zpow_eq_one_iff_dvd _).2 (by exact_mod_cast h3)
    rw [zpow_sub₀ hω0, div_eq_one_iff_eq (zpow_ne_zero _ hω0)] at h4
    exact h4
  refine ⟨ψ, fun x y hx hy => ?_, fun x hx => ?_, fun h => ?_, fun a b hb => ?_⟩
  · obtain ⟨b, hb⟩ := exists_int_sub_div hP D hxi hx
    obtain ⟨c, hc⟩ := exists_int_sub_div hP D hxi hy
    rw [key x b hb, key y c hc, key (x + y) (b + c) (by
      convert hb.add hc using 1
      push_cast
      ring), zpow_add₀ hω0]
  · rw [key x 0 (by simpa using hxi.mul hx), zpow_zero]
  · obtain ⟨D', rfl⟩ : ∃ D', D = D' + 1 := ⟨D - 1, by omega⟩
    have h1 : IntAt P ((qOf P : E) ^ (D' + 1) * (qOf P : E)⁻¹) := by
      convert GlobalTheory.Proof.rationalFractions_represent_primeNormQuotient.intAt_int P ((qOf P : ℤ) ^ D') using 1
      push_cast
      field_simp
      ring
    obtain ⟨b, hb⟩ := exists_int_sub_div hP _ hxi h1
    rw [key _ b hb, hprim.zpow_eq_one_iff_dvd] at h
    obtain ⟨c, rfl⟩ := h
    apply hxi'
    apply reduction_eq_zero_of_integral_div_absNorm
    convert hb.add (GlobalTheory.Proof.rationalFractions_represent_primeNormQuotient.intAt_int P c) using 1
    push_cast
    field_simp
    ring
  · rw [key a b hb, map_zpow₀, hω, ← Complex.exp_int_mul]
    congr 1
    push_cast
    ring
end GlobalTheory.Mem.Col2
