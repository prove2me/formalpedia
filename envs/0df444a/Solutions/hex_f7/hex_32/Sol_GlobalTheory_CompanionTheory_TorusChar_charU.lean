-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.TorusChar.charU
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T00:53:56.244252+00:00
-- url     : https://prove2.me/submissions/17d56034-e085-43ee-9590-18386e3a246e

import Mathlib
import Definitions.hex_6f.hex_9f.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_StrictDominance_UnitaryExtremality_SatPowNonvan
import Definitions.hex_cb.hex_1a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryCharacterFacts
import Theorems.hex_4a.hex_49.Thm_GlobalTheory_CompanionTheory_TorusChar_xi_mul
import Theorems.hex_6e.hex_a2.Thm_GlobalTheory_CompanionTheory_TorusChar_isDiag_tU
import Theorems.hex_d4.hex_de.Thm_GlobalTheory_CompanionTheory_TorusChar_tU_add
import Theorems.hex_eb.hex_7b.Thm_GlobalTheory_CompanionTheory_TorusChar_tU_zero
import Theorems.hex_df.hex_bd.Thm_GlobalTheory_CompanionTheory_TorusChar_exists_decomp
import Theorems.hex_26.hex_d3.Thm_GlobalTheory_CompanionTheory_TorusChar_hom_prod
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_CMVal_coe_latticeSub
import Theorems.hex_29.hex_89.Thm_GlobalTheory_LGrp_checkFun_apply
import Theorems.hex_c8.hex_ac.Thm_GlobalTheory_LGrp_checkFun_checkFun
import Theorems.hex_d1.hex_ea.Thm_GlobalTheory_LGrp_lFactor_singleton
import Theorems.hex_66.hex_1f.Thm_GlobalTheory_LGrp_lFactor_zero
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
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.CMVal.coe_latticeSub
attribute [local simp] GlobalTheory.LGrp.checkFun_apply
attribute [local simp] GlobalTheory.LGrp.checkFun_checkFun
attribute [local simp] GlobalTheory.LGrp.lFactor_singleton
attribute [local simp] GlobalTheory.LGrp.lFactor_zero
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
open GlobalTheory.PRep Formalism.UG GlobalTheory.LFun PositivityTheory.SphericalProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TorusChar
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))]
variable {σ : L →+* L} {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
namespace GlobalTheory.CompanionTheory.TorusChar
theorem _root_.solution : PositivityTheory.SphericalProduct.CharU := by
  intro L _ _ _ ϖ σ q n V _ _ ρ hU ξ y hy he hk
  obtain ⟨-, hσv, hσϖ, hϖ, -, hq, -⟩ := hU
  have h0 : ϖ ≠ 0 := by
    intro h
    rw [h, map_zero] at hϖ
    exact WithZero.coe_ne_zero hϖ.symm
  have hT : ∀ a, IsDiagM ((tU h0 hσϖ n a : GU σ n) : GL (Fin n) L) := isDiag_tU h0 hσϖ
  have hone : ξ 1 = 1 := hk 1 (one_mem _) (by
    intro i j hij
    simp [Matrix.one_apply_ne hij])
  have hmul : ∀ a b, ξ (tU h0 hσϖ n (a + b)) = ξ (tU h0 hσϖ n a) * ξ (tU h0 hσϖ n b) := by
    intro a b
    rw [tU_add]
    exact xi_mul hy he (hT a) (hT b)
  let Φ : (Fin (n / 2) → ℤ) → ℂˣ := fun a => ⟨ξ (tU h0 hσϖ n a), ξ (tU h0 hσϖ n (-a)),
    by rw [← hmul, add_neg_cancel, tU_zero, hone], by rw [← hmul, neg_add_cancel, tU_zero, hone]⟩
  have hΦ : ∀ a b, Φ (a + b) = Φ a * Φ b := fun a b => Units.ext (hmul a b)
  have hq0 : (q : ℂ) ≠ 0 := by
    have : q ≠ 0 := by omega
    exact_mod_cast this
  refine ⟨fun i => Φ (Pi.single i 1) * Units.mk0 (q : ℂ) hq0 ^ ((n : ℤ) - 1 - 2 * (i.val : ℤ)), fun t ht => ?_⟩
  obtain ⟨k, hkK, hkd, hdec⟩ := exists_decomp h0 hσϖ hϖ hσv ht
  have h1 : ξ t = ((Φ (ordVec t) : ℂˣ) : ℂ) := by
    conv_lhs => rw [hdec]
    rw [xi_mul hy he (hT _) hkd, hk k hkK hkd, mul_one]
  rw [h1, hom_prod Φ hΦ, Units.coe_prod]
  unfold chiDeltaU
  refine Finset.prod_congr rfl fun i _ => ?_
  have hi : i.val < n := lt_of_lt_of_le i.2 (Nat.div_le_self n 2)
  rw [dif_pos hi]
  change _ = _ ^ (ordVec t i) * _ ^ (-(ordVec t i) * _)
  simp only [Units.val_zpow_eq_zpow_val, Units.val_mul, Units.val_mk0]
  rw [mul_zpow, mul_assoc, ← zpow_mul, ← zpow_add₀ hq0]
  have : ((n : ℤ) - 1 - 2 * (i.val : ℤ)) * ordVec t i + -(ordVec t i) * ((n : ℤ) - 1 - 2 * (i.val : ℤ)) = 0 := by ring
  rw [this, zpow_zero, mul_one]
end GlobalTheory.CompanionTheory.TorusChar
