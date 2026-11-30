-- Prove2me | solution 1 for GlobalTheory.LawOfSquares.index_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T08:48:13.219609+00:00
-- url     : https://prove2.me/submissions/ac09e82b-2a06-4955-b0f8-19a100f5f415

import Mathlib
import Definitions.hex_3e.hex_34.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThClass
import Definitions.hex_92.hex_21.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsIndexIdeal
import Definitions.hex_a1.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_NotIsOfFinOrderUnitQuot
import Definitions.hex_ce.hex_17.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCommonIndexIdealInfSupLatticesStatement
import Definitions.hex_7e.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DetSpanConjMulIntegralOfIntegralPairingStatement
import Definitions.hex_d6.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsSquareAbsNormConjInvariantMovedPrimesIdealStatement
import Definitions.hex_2e.hex_23.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LawOfSquaresSelfDualSplitLattice
import Theorems.hex_06.hex_94.Thm_P2M_GlobalTheory_LawOfSquares_idlE_mul__520a86f80b3b
import Theorems.hex_b2.hex_c8.Thm_GlobalTheory_LawOfSquares_idlE_inj
import Theorems.hex_a9.hex_76.Thm_GlobalTheory_LawOfSquares_detSpan_std_le
import Theorems.hex_34.hex_e5.Thm_GlobalTheory_LawOfSquares_smul_single_mem
import Theorems.hex_72.hex_55.Thm_GlobalTheory_LawOfSquares_pow_mem_detSpan
import Theorems.hex_a0.hex_b4.Thm_GlobalTheory_LawOfSquares_detSpan_std
import Theorems.hex_74.hex_4b.Thm_GlobalTheory_LawOfSquares_exists_idlE
import Theorems.hex_7b.hex_a0.Thm_GlobalTheory_LawOfSquares_absNorm_conjId
import Theorems.hex_fc.hex_a4.Thm_GlobalTheory_LawOfSquares_eq_of_le_of_absNorm
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_bf.hex_9c.Thm_GlobalTheory_BetaEx_bdd_of_unimod
import Theorems.hex_3b.hex_a6.Thm_GlobalTheory_BetaEx_detSpan_mono
import Theorems.hex_37.hex_57.Thm_GlobalTheory_BetaEx_exists_smul_std
import Theorems.hex_cf.hex_18.Thm_GlobalTheory_BetaEx_mem_std
import Theorems.hex_6c.hex_f3.Thm_GlobalTheory_Capelli_polar_apply
import Theorems.hex_d3.hex_8a.Thm_GlobalTheory_ClassScalarCompare_absNorm_ne_zero
import Theorems.hex_1d.hex_34.Thm_GlobalTheory_ClassScalarCompare_conjMod_idlE
import Theorems.hex_86.hex_57.Thm_GlobalTheory_ClassScalarCompare_mem_conjMod
import Theorems.hex_93.hex_fe.Thm_GlobalTheory_ClassScalarCompare_smul_eq_idlE_mul
import Theorems.hex_7a.hex_a5.Thm_GlobalTheory_Harm_dotPairing_apply
import Theorems.hex_0e.hex_86.Thm_GlobalTheory_Harm_letterEquiv_symm_xVar
import Theorems.hex_7b.hex_4b.Thm_GlobalTheory_Harm_letterEquiv_symm_yVar
import Theorems.hex_5c.hex_90.Thm_GlobalTheory_StdHarm_mem_std
import Theorems.hex_9a.hex_e0.Thm_GlobalTheory_T_detSpan_conj_mul_integral_of_integral_pairing
import Theorems.hex_6b.hex_3e.Thm_GlobalTheory_T_exists_common_indexIdeal_inf_sup_lattices
import Theorems.hex_32.hex_b3.Thm_GlobalTheory_T_isSquare_absNorm_conjInvariant_movedPrimes_ideal
import Theorems.hex_ef.hex_60.Thm_GlobalTheory_formPairMatrix_apply
import Theorems.hex_57.hex_5a.Thm_GlobalTheory_innerFormLeft_apply
import Theorems.hex_34.hex_f0.Thm_GlobalTheory_pairingMatrix_apply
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
attribute [local simp] GlobalTheory.Capelli.polar_apply
attribute [local simp] GlobalTheory.Harm.dotPairing_apply
attribute [local simp] GlobalTheory.Harm.letterEquiv_symm_xVar
attribute [local simp] GlobalTheory.Harm.letterEquiv_symm_yVar
attribute [local simp] GlobalTheory.formPairMatrix_apply
attribute [local simp] GlobalTheory.innerFormLeft_apply
attribute [local simp] GlobalTheory.pairingMatrix_apply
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
set_option autoImplicit false
open GlobalTheory GlobalTheory.LawOfSquares
open NumberField IsDedekindDomain Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.IndefiniteRowSideFullHecke.DeterminantCharacterIdentity GlobalTheory.BetaEx GlobalTheory.ClassScalarCompare
variable {E : Type} [Field E] [NumberField E] {n : ℕ}
variable [IsCMField E]
namespace GlobalTheory.LawOfSquares
theorem _root_.solution (H : Host E) (L : Submodule (𝓞 E) (Fin n → E)) (cc : Ideal (𝓞 E))
    (hL : (⟨L⟩ : GenLat E n).Unimod) (hS : GenLat.SplitSupp H (⟨L⟩ : GenLat E n))
    (h1 : cc ⊔ conjId H cc = ⊤) (h2 : detSpan L * idlE (conjId H cc) = idlE cc) :
    ∃ k : ℕ, k ≠ 0 ∧ (L ⊓ stdLat E n).toAddSubgroup.relIndex L.toAddSubgroup = Ideal.absNorm cc * k ^ 2 := by
  have hb : Bdd (stdLat E n ⊔ L) := by
    obtain ⟨k, hk, h⟩ := bdd_of_unimod ⟨L⟩ hL
    refine ⟨k, hk, fun v hv => ?_⟩
    obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.1 hv
    rw [smul_add]
    exact add_mem (Submodule.smul_mem _ _ hx) (h y hy)
  obtain ⟨𝔞, a0, e1, e2, e3⟩ := GlobalTheory.T.exists_common_indexIdeal_inf_sup_lattices E n L (stdLat E n) hb fun m _ => exists_smul_std m
  obtain ⟨𝔟, e4⟩ := exists_idlE ((detSpan_mono (inf_le_right : L ⊓ stdLat E n ≤ _)).trans detSpan_std_le)
  rw [detSpan_std, smul_eq_idlE_mul] at e2
  rw [e4, smul_eq_idlE_mul] at e1
  have c0 := absNorm_ne_zero h1
  have c1 : cc ≠ ⊥ := by rwa [Ne, Ideal.absNorm_eq_zero_iff] at c0
  have c2 : conjId H cc ≠ ⊥ := by rwa [Ne, ← Ideal.absNorm_eq_zero_iff, absNorm_conjId]
  have e5 : 𝔟 * conjId H cc = 𝔞 * cc := idlE_inj (by rw [idlE_mul', idlE_mul', e1, mul_assoc, h2])
  have e6 : Ideal.absNorm 𝔟 = Ideal.absNorm 𝔞 := by
    have := congrArg Ideal.absNorm e5
    rw [map_mul, map_mul, absNorm_conjId] at this
    exact mul_right_cancel₀ c0 this
  have pair : ∀ v ∈ L ⊓ stdLat E n, ∀ w ∈ stdLat E n ⊔ L,
      ∑ j, IsCMField.complexConj E (v j) * w j ∈ (algebraMap (𝓞 E) E).range := by
    intro v hv w hw
    obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.1 hw
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
    refine add_mem (Subring.sum_mem _ fun j _ => ?_) ((hL v).1 hv.1 y hy)
    obtain ⟨a, ha⟩ := (mem_std _).1 hv.2 j
    obtain ⟨b, hb⟩ := (mem_std _).1 hx j
    exact mul_mem ⟨H.bar a, by rw [← ha]; exact H.bar_eq a⟩ ⟨b, hb⟩
  have e7 : idlE (conjId H 𝔟) * detSpan (stdLat E n ⊔ L) ≤ 1 := by
    refine Submodule.mul_le.2 fun x hx y hy => ?_
    rw [← conjMod_idlE, mem_conjMod, ← e4] at hx
    have := GlobalTheory.T.detSpan_conj_mul_integral_of_integral_pairing E n _ _ pair _ hx y hy
    rw [IsCMField.complexConj_apply_apply] at this
    exact Submodule.mem_one.2 this
  have e8 : conjId H 𝔟 = 𝔞 := by
    refine eq_of_le_of_absNorm ?_ a0 (by rw [absNorm_conjId, e6])
    have : idlE (conjId H 𝔟) ≤ idlE 𝔞 := by
      calc idlE (conjId H 𝔟) = idlE (conjId H 𝔟) * 1 := (mul_one _).symm
        _ = idlE 𝔞 * (idlE (conjId H 𝔟) * detSpan (stdLat E n ⊔ L)) := by rw [e2]; ring
        _ ≤ idlE 𝔞 * 1 := mul_le_mul_right e7 _
        _ = _ := mul_one _
    exact (Submodule.map_le_map_iff_of_injective (FaithfulSMul.algebraMap_injective (𝓞 E) E) _ _).1 this
  obtain ⟨𝔡, rfl⟩ : cc ∣ 𝔟 :=
    (Ideal.isCoprime_iff_sup_eq.2 h1).dvd_of_dvd_mul_right ⟨𝔞, by rw [e5, mul_comm]⟩
  have e9 : conjId H 𝔡 = 𝔡 := by
    have : conjId H (cc * 𝔡) = conjId H cc * conjId H 𝔡 := Ideal.map_mul _ _ _
    rw [← e8, this] at e5
    apply mul_left_cancel₀ (mul_ne_zero c1 c2)
    calc _ = conjId H cc * conjId H 𝔡 * cc := by ring
      _ = _ := by rw [← e5]; ring
  have d0 : Ideal.absNorm 𝔡 ≠ 0 := by
    rintro h
    rw [map_mul, h, mul_zero, eq_comm, Ideal.absNorm_eq_zero_iff] at e6
    exact a0 e6
  obtain ⟨m, -, -, m2, m3⟩ := hS
  have hm : m ^ n ∈ 𝔡 := by
    have := pow_mem_detSpan (M := L ⊓ stdLat E n) m fun i => ⟨m2 (Submodule.smul_mem_smul
      (Ideal.mem_span_singleton_self m) (by simpa using smul_single_mem (E := E) 1 i)), smul_single_mem m i⟩
    rw [e4] at this
    obtain ⟨y, hy, e⟩ := this
    have : y = m ^ n := RingOfIntegers.ext e
    rw [← this]
    exact Ideal.le_of_dvd (Dvd.intro_left cc rfl) hy
  obtain ⟨k, hk⟩ := GlobalTheory.T.isSquare_absNorm_conjInvariant_movedPrimes_ideal E H 𝔡 (by rwa [Ne, Ideal.absNorm_eq_zero_iff] at d0) e9
    fun P hP hle => m3 P hP (hP.mem_of_pow_mem (r := m) n (hle hm))
  refine ⟨k, by rintro rfl; exact d0 hk, ?_⟩
  rw [← e3, ← e6, map_mul, hk, sq]
end GlobalTheory.LawOfSquares
