-- Prove2me | solution 1 for GlobalTheory.MinorShiftJet.jetAt0_subst_linear
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T16:27:04.706002+00:00
-- url     : https://prove2.me/submissions/79e8a144-7441-422d-87ba-3e90a8b78f4a

import Mathlib
import Definitions.hex_b8.hex_e5.Def_Formalism_LocalToGlobal_CharacterGerms_ContentLargeFromSupplies
import Definitions.hex_9e.hex_92.Def_Formalism_LocalToGlobal_CharacterGerms_ContentZeroAt
import Definitions.hex_46.hex_01.Def_Formalism_LocalToGlobal_CharacterGerms_LatticeInclusionFormsInjective
import Definitions.hex_4f.hex_de.Def_Formalism_LocalToGlobal_CharacterGerms_CoeffIterateZero
import Definitions.hex_7e.hex_fb.Def_Formalism_LocalToGlobal_CharacterGerms_CartesianBoundOnCurves
import Definitions.hex_ef.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ConstantCoeffSubstSame
import Theorems.hex_1d.hex_94.Thm_GlobalTheory_MinorShiftJet_pderiv_subst
import Theorems.hex_e1.hex_9a.Thm_GlobalTheory_MinorShiftJet_constantCoeff_subst_same
import Theorems.hex_37.hex_59.Thm_GlobalTheory_MinorShiftJet_jetAt0_add_left
import Theorems.hex_fb.hex_ce.Thm_GlobalTheory_MinorShiftJet_jetAt0_C_mul
import Theorems.hex_91.hex_89.Thm_GlobalTheory_MinorShiftJet_jetAt0_monomial
import Theorems.hex_25.hex_44.Thm_GlobalTheory_MinorShiftJet_jetAt0_sum_left
import Theorems.hex_19.hex_bd.Thm_GlobalTheory_MinorShiftJet_jetAt0_sum_smul_right
import Theorems.hex_07.hex_59.Thm_GlobalTheory_MinorShiftJet_jetAt0_mul_X
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_44.hex_5e.Thm_Formalism_BaseCaseIdentities_OrdGE_add
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_6f.hex_4e.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_add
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
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on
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
open scoped BigOperators
open MvPowerSeries Formalism.IncomingBounds Formalism.L2.FormalSeriesBounds
open GlobalTheory GlobalTheory.MinorShiftJet
variable {k : Type} [CommRing k]
variable {K : Type} [Field K]
namespace GlobalTheory.MinorShiftJet
theorem _root_.solution {σ τ : Type} [Fintype σ] [Fintype τ] (M : σ → τ → K) (Q : MvPolynomial τ K)
    (G : MvPowerSeries σ K) :
    jetAt0 Q (subst (fun s => ∑ t, M s t • (X t : MvPowerSeries τ K)) G) =
      jetAt0 (MvPolynomial.aeval (fun t => ∑ s, MvPolynomial.C (M s t) * MvPolynomial.X s) Q) G := by
  classical
  have ha : ∀ s, constantCoeff (∑ t, M s t • (X t : MvPowerSeries τ K)) = 0 := by
    intro s; simp [map_sum]
  induction Q using MvPolynomial.induction_on generalizing G with
  | C c =>
    rw [MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, ← MvPolynomial.monomial_zero',
      ← MvPolynomial.monomial_zero', jetAt0_monomial, jetAt0_monomial,
      coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply, constantCoeff_subst_same ha]
    simp [mfact]
  | add p q hp hq => rw [map_add, jetAt0_add_left, jetAt0_add_left, hp, hq]
  | mul_X p t hp =>
    rw [jetAt0_mul_X, pderiv_subst ha, map_mul, MvPolynomial.aeval_X, Finset.mul_sum, jetAt0_sum_left]
    have : ∀ s, pderiv K t (∑ t, M s t • (X t : MvPowerSeries τ K)) = C (M s t) := by
      intro s
      rw [map_sum, Finset.sum_eq_single t]
      · rw [Derivation.map_smul, pderiv_X_self, smul_eq_C_mul, mul_one]
      · intro b _ hb
        rw [Derivation.map_smul, pderiv_X_of_ne hb, smul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp only [this]
    simp only [mul_comm _ (C _ : MvPowerSeries τ K), ← smul_eq_C_mul]
    rw [jetAt0_sum_smul_right]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [hp, mul_left_comm, jetAt0_C_mul, jetAt0_mul_X]
end GlobalTheory.MinorShiftJet
