-- Prove2me | solution 1 for GlobalTheory.GalChar.hostHeckeFrame_localisation_character_spec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T05:03:46.897201+00:00
-- url     : https://prove2.me/submissions/dc4f16ec-ff90-4697-8d24-aff53063dabc

import Mathlib
import Definitions.hex_a4.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UniversalAnticyclotomicCharacterLaws
import Definitions.hex_b4.hex_89.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsOpenKerOfInfConn
import Definitions.hex_e6.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DenseRangeUnits
import Definitions.hex_cc.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeCharacterUnramifiedAeAndExistsLevel
import Definitions.hex_a9.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNatCongrOfAbsNormPrime
import Definitions.hex_cd.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HostCmEmbeddingProperties
import Definitions.hex_3f.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CompletelySplitPrimeHostPlaceProperties
import Definitions.hex_ee.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPadicAlgClRingEquivComplexCompEqOfCountabl
import Definitions.hex_2a.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EmbeddingClosedIntegral
import Definitions.hex_30.hex_04.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsPlaceOverMoveValConjPl
import Definitions.hex_2a.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BijectiveCmType
import Definitions.hex_e9.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemZpowersOfTameGen
import Definitions.hex_03.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsGeneratorSqEqOfSqMemZpowers
import Definitions.hex_af.hex_36.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValuedPowSubOneLtOne
import Definitions.hex_d3.hex_04.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InertialOrderFifteenCharAuxiliaryPrimeSpec
import Theorems.hex_7a.hex_02.Thm_GlobalTheory_GalChar_continuous_units
import Theorems.hex_13.hex_a7.Thm_GlobalTheory_GalChar_AlmostIn_mul
import Theorems.hex_c6.hex_b2.Thm_GlobalTheory_GalChar_AlmostIn_inv
import Theorems.hex_17.hex_15.Thm_GlobalTheory_GalChar_almostIn_of_valuesIn
import Theorems.hex_59.hex_9a.Thm_GlobalTheory_GalChar_block_loc
import Theorems.hex_a3.hex_75.Thm_GlobalTheory_GalChar_isAlgPos_mul
import Theorems.hex_35.hex_eb.Thm_GlobalTheory_GalChar_IsGal_frob
import Theorems.hex_9c.hex_db.Thm_GlobalTheory_GalChar_IsGal_unr_iff
import Theorems.hex_0f.hex_2d.Thm_GlobalTheory_GalChar_IsGal_ramExactly
import Theorems.hex_a1.hex_e8.Thm_GlobalTheory_GalChar_IsGal_pow_eq_one
import Theorems.hex_78.hex_d2.Thm_GlobalTheory_GalChar_IsGal_cont
import Theorems.hex_96.hex_aa.Thm_GlobalTheory_GalChar_IsGal_isOpen_ker
import Theorems.hex_e4.hex_c2.Thm_GlobalTheory_GalChar_IsGal_dec_triv
import Theorems.hex_d2.hex_e9.Thm_GlobalTheory_GalChar_continuous_cyc
import Theorems.hex_28.hex_fe.Thm_GlobalTheory_GalChar_exists_isGal
import Theorems.hex_22.hex_d9.Thm_GlobalTheory_GalChar_odd_r
import Theorems.hex_9a.hex_d8.Thm_GlobalTheory_GalChar_inertialOrderFifteenChar_auxiliaryPrime_spec
import Theorems.hex_3f.hex_05.Thm_GlobalTheory_GalChar_exists_isAlgPos_mu0
import Theorems.hex_a5.hex_27.Thm_GlobalTheory_GalChar_block_alg
import Theorems.hex_9f.hex_68.Thm_GlobalTheory_GalChar_del_alg
import Theorems.hex_e6.hex_4e.Thm_GlobalTheory_GalChar_IsGal_anti
import Theorems.hex_e6.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_frob
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_b9.hex_84.Thm_Formalism_L2_Host_HChar_IsUnitary_inv
import Theorems.hex_05.hex_47.Thm_Formalism_L2_Host_HChar_IsUnitary_mul
import Theorems.hex_6d.hex_1a.Thm_Formalism_L2_Host_HChar_LevelLe_inv
import Theorems.hex_2a.hex_12.Thm_Formalism_L2_Host_HChar_LevelLe_mul
import Theorems.hex_b4.hex_c8.Thm_Formalism_L2_Host_HChar_ResEta_mul
import Theorems.hex_9d.hex_77.Thm_Formalism_L2_Host_HChar_TrivOn_inv
import Theorems.hex_a8.hex_18.Thm_Formalism_L2_Host_HChar_TrivOn_mul
import Theorems.hex_e5.hex_e8.Thm_Formalism_L2_Host_HChar_UnrAt_inv
import Theorems.hex_e3.hex_0d.Thm_Formalism_L2_Host_HChar_UnrAt_mul
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_57.hex_6b.Thm_GlobalTheory_HeckeGal_IsLAdicOf_dec_triv
import Theorems.hex_4c.hex_7e.Thm_GlobalTheory_HeckeGal_IsLAdicOf_frob
import Theorems.hex_d1.hex_e7.Thm_GlobalTheory_HeckeGal_IsLAdicOf_inv
import Theorems.hex_4b.hex_08.Thm_GlobalTheory_HeckeGal_IsLAdicOf_mul
import Theorems.hex_8e.hex_fe.Thm_GlobalTheory_HeckeGal_IsLAdicOf_pow_eq_one
import Theorems.hex_ee.hex_b1.Thm_GlobalTheory_HeckeGal_IsLAdicOf_unr_iff
import Theorems.hex_d3.hex_cf.Thm_GlobalTheory_HeckeGal_isAlgPos_zero_of_orderDvd
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_ee.hex_9a.Thm_GlobalTheory_Mem_Chr_HChar_IsUnitary_inv
import Theorems.hex_52.hex_44.Thm_GlobalTheory_Mem_Chr_HChar_IsUnitary_mul
import Theorems.hex_44.hex_2b.Thm_GlobalTheory_Mem_Chr_HChar_LevelLe_inv
import Theorems.hex_61.hex_23.Thm_GlobalTheory_Mem_Chr_HChar_LevelLe_mul
import Theorems.hex_f8.hex_ed.Thm_GlobalTheory_Mem_Chr_HChar_ResEta_mul
import Theorems.hex_c5.hex_c0.Thm_GlobalTheory_Mem_Chr_HChar_TrivOn_inv
import Theorems.hex_89.hex_51.Thm_GlobalTheory_Mem_Chr_HChar_TrivOn_mul
import Theorems.hex_fa.hex_0b.Thm_GlobalTheory_Mem_Chr_HChar_UnrAt_inv
import Theorems.hex_ee.hex_fe.Thm_GlobalTheory_Mem_Chr_HChar_UnrAt_mul
import Theorems.hex_dc.hex_a0.Thm_ReciprocityTheory_Neutral_Bridge_HCFR_isOpen_ker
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
open NumberField IsDedekindDomain Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.Host Formalism.BasicNotions Formalism.FrobeniusOrbits GlobalTheory.HeckeGal
open GlobalTheory GlobalTheory.GalChar
attribute [local instance 10000] isTorsionFree_field
variable {R : Ranks} {H : Formalism.BasicNotions.Host R} {Ω : Type} [Field Ω] [Algebra H.E Ω] {cc : Ω ≃+* Ω}
  {e : Fin R.m → R.Psi → ℚ} (C : GlobalTheory.Mem.Chr.HFrame H e) {art : Ideles H.E →* Gab H.E Ω}
variable [IsAlgClosure H.E Ω]
namespace GlobalTheory.GalChar
theorem _root_.solution (hcc : IsCMConjOm H.E Ω cc) (ha : IsGlobalArtin art) (he : ∀ j τ, ∃ z : ℤ, e j τ = z) :
    LocalisationCharacterSpec H cc C art := by
  intro l _ O _ _ _ _ _ _ _ hO κ hκ ι K _ ε f hf j Q ψ hψ hQ hμ hη hδ hψv
  have hl : l.Prime := Fact.out
  obtain ⟨hp, hpl, hpg, -, hD⟩ := inertialOrderFifteenChar_auxiliaryPrime_spec C (l := l)
  obtain ⟨a, ha'⟩ := hψ.ord
  have hla : 0 < l ^ a := pow_pos hl.pos a
  have hψa := isAlgPos_zero_of_orderDvd hla ha'
  obtain ⟨ps, hps⟩ := exists_isGal hO hκ ha hψa hf (almostIn_of_valuesIn hψv)
  obtain ⟨n0, h0⟩ := exists_isAlgPos_mu0 C he j
  obtain ⟨n, hn⟩ := block_alg C ⟨_, isAlgPos_mul h0 (isAlgPos_mul (del_alg C l) hψa)⟩
  obtain ⟨r, hr⟩ := exists_isGal hO hκ ha hn hf
    (((almostIn_of_valuesIn hμ).mul ((almostIn_of_valuesIn hδ).mul (almostIn_of_valuesIn hψv))).block hη (odd_r R))
  let cy : G H.E Ω →* Oˣ := (Units.map (algebraMap ℤ_[l] O).toMonoidHom).comp (cycZ (F := H.E) (Ω := Ω) l)
  have hcy : Continuous cy := continuous_units cy (continuous_cyc hO hκ)
  have h1 : r * cy ^ (-(((1 : ℕ) : ℤ) - 1)) = r := by simp
  refine ⟨fun c => r * cy ^ (-((c : ℤ) - 1)), ps, ⟨n, by beta_reduce; rw [h1]; exact hr⟩, hps, fun c => ?_, fun c => by beta_reduce; rw [h1],
    fun v hv A hA => ?_, fun g => ⟨a, hps.pow_eq_one ha ha' g⟩, hps.isOpen_ker hO hκ ha hla ha',
    hps.anti hcc ha (hps.cont hO hκ) hψ.triv, hps.ramExactly ha hψ.ram,
    fun v hv A hA σ hσ => hps.dec_triv hO hκ ha hA (hψ.atl v hv) hσ, fun w w1 w2 w3 w4 => ?_⟩
  · exact Units.continuous_val.comp ((continuous_units r hr.2.1).mul (hcy.zpow _))
  · beta_reduce
    rw [h1]
    have hvl : ((l : ℕ) : 𝓞 H.E) ∉ v.asIdeal := fun h => (hψ.ram v).1 (fun x _ => hψ.atl v h x) hv
    by_contra hn
    push Not at hn
    refine (hψ.ram v).1 (fun x hx => ?_) hv
    have := (hr.unr_iff ha (Or.inl hvl) hA).1 hn x hx
    rwa [block_loc (C.isEta.unr v) hx, HChar.loc_mul, HChar.loc_mul, (C.isMu0 j).unr v (hQ v hv).1 x hx,
      hD.unr v (hQ v hv).2 x hx, one_mul, one_mul] at this
  · have hu : (C.mu0 j * (delAt H C l * ψ)).UnrAt w := ((C.isMu0 j).unr w w2).mul ((hD.unr w w3).mul ((hψ.ram w).2 w4))
    refine ⟨hu.mul (C.isEta.unr w).inv, fun B σ hB hσ => ?_⟩
    beta_reduce
    rw [h1]
    have e1 := hr.frob ha (Or.inl w1) (fun x hx => (block_loc (C.isEta.unr w) hx).trans (hu x hx)) hB hσ
    rw [block_val, mul_inv, ← Complex.cpow_neg, ← Units.val_inv_eq_inv_val] at e1
    refine Eq.trans ?_ e1.symm
    congr 2
    unfold Ranks.nV
    push_cast
    ring
end GlobalTheory.GalChar
