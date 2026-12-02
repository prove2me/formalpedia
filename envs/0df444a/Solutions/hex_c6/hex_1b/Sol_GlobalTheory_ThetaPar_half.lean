-- Prove2me | solution 1 for GlobalTheory.ThetaPar.half
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T12:51:45.648751+00:00
-- url     : https://prove2.me/submissions/d6efc040-8f5d-465f-920e-62c65efd8760

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_0a.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DifferentiableSqTh
import Definitions.hex_d7.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_Cval
import Definitions.hex_ca.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LatticeInvariantsPeriodPairDictionary
import Definitions.hex_13.hex_17.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntSerOfIsWq
import Definitions.hex_ba.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormNatCastLe
import Definitions.hex_00.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormThetaTranslateValueAtZeroPadicPeriodicStatement
import Definitions.hex_73.hex_94.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormSubAbscissaEqOneOfUnitDiscrIntegralChordsStatement
import Definitions.hex_13.hex_07.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormTangentDenominatorEqOneOfUnitDiscrDoubleStatement
import Definitions.hex_fb.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicModelEquationTangentAtLatticeParameterStatement
import Definitions.hex_94.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicModelChordLawSumAndDifferenceStatement
import Definitions.hex_8f.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicModelTangentLawAtDoubleStatement
import Definitions.hex_f4.hex_71.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TranslateModifiedSigmaAddMulSubAtZeroStatement
import Definitions.hex_23.hex_56.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TranslateModifiedSigmaTwoMulAtZeroStatement
import Definitions.hex_c3.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsOtherHalfPeriodStatement
import Definitions.hex_f8.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaTranslateLogNormParallelogramLaw
import Theorems.hex_17.hex_f8.Thm_GlobalTheory_ThetaPar_ctx
import Theorems.hex_a0.hex_f7.Thm_GlobalTheory_ThetaPar_tors_laq
import Theorems.hex_16.hex_35.Thm_GlobalTheory_ThetaPar_natmul_mem
import Theorems.hex_1d.hex_c8.Thm_GlobalTheory_ThetaPar_tors_neg
import Theorems.hex_80.hex_83.Thm_GlobalTheory_ThetaPar_generic
import Theorems.hex_91.hex_72.Thm_GlobalTheory_ThetaPar_logc_per
import Theorems.hex_8d.hex_84.Thm_GlobalTheory_ThetaPar_logc_neg
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_bb.hex_c7.Thm_GlobalTheory_T_exists_half_period_sub_not_mem_of_isLat
import Theorems.hex_5b.hex_30.Thm_GlobalTheory_latticeIsogeny_latticePoint
import Theorems.hex_4d.hex_95.Thm_GlobalTheory_latticePointEquiv_mk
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
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.latticeIsogeny_latticePoint
attribute [local simp] GlobalTheory.latticePointEquiv_mk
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
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators
noncomputable section
open GlobalTheory GlobalTheory.ThetaPar
open GlobalTheory.EvenTheta GlobalTheory.ThetaTransl
variable {p : ℕ} [Fact p.Prime]
namespace GlobalTheory.ThetaPar
theorem _root_.solution (D : D7) (cc : Ideal (𝓞 D.host.K)) (δ : ℂ) (g : GL3Theta.G1 p) (hg : GL3Theta.At D cc δ g)
    (hx : ∀ s : ℂ, GL3Theta.Tors1 p g.abelian₂ s → ‖xAt g s‖ ≤ 1) (P : ℂ)
    (hP : GL3Theta.Tors1 p g.abelian₂ P) (h2 : 2 * P ∈ g.abelian₂) : logc g P = 0 := by
  obtain ⟨hlat, -⟩ := ctx D cc δ g hg
  obtain ⟨n, hn, hnp, hnP⟩ := hP.2
  have hp2 : Nat.Coprime 2 p := by
    by_contra hc
    have hp : p = 2 := by
      have := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).not.1 hc
      push_neg at this
      exact ((Nat.prime_dvd_prime_iff_eq Nat.prime_two (Fact.out : p.Prime)).1 this).symm
    subst hp
    have hodd : ¬ 2 ∣ n := fun hd => by
      have := Nat.Coprime.coprime_dvd_left hd hnp
      norm_num at this
    obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k + 1 := ⟨n / 2, by omega⟩
    apply hP.1
    have e : P = ((2 * k + 1 : ℕ) : ℂ) * P - (k : ℂ) * (2 * P) := by push_cast; ring
    rw [e]
    exact sub_mem hnP (natmul_mem h2 k)
  have tors2 : ∀ z : ℂ, 2 * z ∈ g.abelian₂ → z ∉ g.abelian₂ → GL3Theta.Tors1 p g.abelian₂ z :=
    fun z hz hz' => ⟨hz', 2, two_pos, hp2, by exact_mod_cast hz⟩
  obtain ⟨P', h2', hP', hd⟩ := GlobalTheory.T.exists_half_period_sub_not_mem_of_isLat g.abelian₂ hlat P h2 hP.1
  set R := P - P' with hR
  have h2R : 2 * R ∈ g.abelian₂ := by rw [hR, mul_sub]; exact sub_mem h2 h2'
  have tP' := tors2 P' h2' hP'
  have tR := tors2 R h2R hd
  have hPP : P + P' = R + 2 * P' := by rw [hR]; ring
  have hPP' : P + P' ∉ g.abelian₂ := by
    rw [hPP]; exact fun h => hd (by simpa using sub_mem h h2')

  have e1 := generic D cc δ g hg hx P P' hP tP' hPP' hd
  rw [hPP, logc_per D cc δ g hg (tors_laq tR.2) hd h2'] at e1

  have hPR : P + R = -P' + 2 * P := by rw [hR]; ring
  have hPR' : P - R = P' := by rw [hR]; ring
  have hPRn : P + R ∉ g.abelian₂ := by
    rw [hPR]; exact fun h => hP' (by simpa using neg_mem (sub_mem h h2))
  have e2 := generic D cc δ g hg hx P R hP tR hPRn (by rw [hPR']; exact hP')
  rw [hPR, hPR', logc_per D cc δ g hg (tors_laq (tors_neg tP'.2)) (fun h => hP' (by simpa using neg_mem h)) h2,
    logc_neg D cc δ g hg (tors_laq tP'.2) hP'] at e2

  have hP'R : P' + R = P := by rw [hR]; ring
  have hP'R' : P' - R = -P + 2 * P' := by rw [hR]; ring
  have hP'Rn : P' - R ∉ g.abelian₂ := by
    rw [hP'R']; exact fun h => hP.1 (by simpa using neg_mem (sub_mem h h2'))
  have e3 := generic D cc δ g hg hx P' R tP' tR (by rw [hP'R]; exact hP.1) hP'Rn
  rw [hP'R, hP'R', logc_per D cc δ g hg (tors_laq (tors_neg hP.2)) (fun h => hP.1 (by simpa using neg_mem h)) h2',
    logc_neg D cc δ g hg (tors_laq hP.2) hP.1] at e3
  linarith
end GlobalTheory.ThetaPar
