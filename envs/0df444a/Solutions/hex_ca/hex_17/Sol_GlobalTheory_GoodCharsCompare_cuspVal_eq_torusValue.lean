-- Prove2me | solution 1 for GlobalTheory.GoodCharsCompare.cuspVal_eq_torusValue
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T01:38:09.91402+00:00
-- url     : https://prove2.me/submissions/67874564-ebe1-4e1a-87b8-12a681012f25

import Mathlib
import Definitions.hex_5f.hex_33.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_CuspValueComparison
import Definitions.hex_d0.hex_e0.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_TameCharacterTorusValues
import Definitions.hex_21.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusOrbitDegreeOverPrimeFieldFbar
import Theorems.hex_04.hex_5d.Thm_GlobalTheory_GoodCharsCompare_isInt
import Theorems.hex_46.hex_56.Thm_GlobalTheory_GoodCharsCompare_nodup_minpoly
import Theorems.hex_9e.hex_60.Thm_GlobalTheory_GoodCharsCompare_card_rootsBar
import Theorems.hex_c6.hex_b3.Thm_GlobalTheory_GoodCharsCompare_dg_pos
import Theorems.hex_f8.hex_ac.Thm_GlobalTheory_GoodCharsCompare_frobenius_orbit_degreeOverPrimeFieldFbar
import Theorems.hex_99.hex_c4.Thm_GlobalTheory_GoodCharsCompare_roots_minpoly
import Theorems.hex_2e.hex_6d.Thm_GlobalTheory_GoodCharsCompare_labelChar_eq
import Theorems.hex_1f.hex_3e.Thm_GlobalTheory_GoodCharsCompare_charpoly_eq_pow
import Theorems.hex_70.hex_f0.Thm_GlobalTheory_GoodCharsCompare_rootsBar_pow
import Theorems.hex_ab.hex_25.Thm_GlobalTheory_GoodCharsCompare_finrank_eig
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
open GlobalTheory GlobalTheory.GoodCharsCompare
open Polynomial Formalism.CyclotomicNorms GlobalTheory.IndefiniteRowSideFullHecke.CuspValueComparison GlobalTheory.IndefiniteRowSideFullHecke.TameCharacterTorusValues
variable {g : ℕ} [Fact g.Prime]
namespace GlobalTheory.GoodCharsCompare
theorem _root_.solution (ω : Fbar g →*₀ ℂ) {ι : Type} [Fintype ι] [DecidableEq ι] (hd : 0 < Fintype.card ι)
    (M : Matrix ι ι (ZMod g)) {x y : Fbar g} (hx : x ^ (g ^ Fintype.card ι - 1) = 1)
    (h : minpoly (ZMod g) M = minpoly (ZMod g) y) {m : ℕ} (hm : ω y = rootC (g ^ Fintype.card ι - 1) ^ m) :
    cuspVal ω x M = torusValue g (Fintype.card ι) (dg y) (ω x) m := by
  classical
  obtain ⟨k, hk⟩ := charpoly_eq_pow M h
  have hdk : Fintype.card ι = dg y * k := by
    rw [← M.charpoly_natDegree_eq_dim, hk, (minpoly.monic (isInt y)).natDegree_pow, mul_comm]
  have hk0 : 0 < k := Nat.pos_of_mul_pos_left (hdk ▸ hd)
  have hq : Fintype.card ι / dg y = k := by rw [hdk, Nat.mul_div_cancel_left _ (dg_pos y)]
  have hR : (rootsBar M.charpoly).toFinset = (rootsBar (minpoly (ZMod g) y)).toFinset := by
    rw [hk, rootsBar_pow, Multiset.toFinset_nsmul _ _ hk0.ne']
  have hcard : (rootsBar (minpoly (ZMod g) y)).toFinset.card = dg y := by
    rw [Multiset.toFinset_card_of_nodup (nodup_minpoly y), card_rootsBar]
  rw [cuspVal, if_pos ⟨_, k, minpoly.irreducible (isInt y), hk⟩, torusValue, hq]
  have e1 : ∀ z ∈ (rootsBar (minpoly (ZMod g) y)).toFinset,
      labelChar ω (Fintype.card ι) x z * ∏ i ∈ Finset.Ico 1 (Module.finrank (Fbar g)
            (Module.End.eigenspace (Matrix.toLin' (M.map (algebraMap (ZMod g) (Fbar g)))) z)),
          (1 - (g : ℂ) ^ (dg y * i)) =
      labelChar ω (Fintype.card ι) x z * ∏ i ∈ Finset.Ico 1 k, (1 - (g : ℂ) ^ (dg y * i)) := by
    intro z hz
    rw [finrank_eig M h hk (Multiset.mem_toFinset.1 hz)]
  have e2 : ∑ z ∈ (rootsBar (minpoly (ZMod g) y)).toFinset, labelChar ω (Fintype.card ι) x z =
      ∑ i ∈ Finset.range (dg y), ω x ^ (m * g ^ i) := by
    rw [roots_minpoly, Finset.sum_image]
    · refine Finset.sum_congr rfl fun i _ => labelChar_eq ω hd hx ?_
      rw [map_pow, hm, ← pow_mul]
    · intro i hi j hj h
      exact (frobenius_orbit_degreeOverPrimeFieldFbar y).2 i (by simpa using hi) j (by simpa using hj) h
  have e3 : ∏ i ∈ Finset.Ico 1 k, (1 - (g : ℂ) ^ (dg y * i)) =
      (-1) ^ (k - 1) * ∏ i ∈ Finset.Ico 1 k, ((g : ℂ) ^ (dg y * i) - 1) := by
    rw [← Nat.card_Ico, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => by ring
  have e4 : (-1 : ℂ) ^ (Fintype.card ι - 1) * (-1) ^ (k - 1) = (-1) ^ (Fintype.card ι - k) := by
    have hle : k ≤ Fintype.card ι := hdk ▸ Nat.le_mul_of_pos_left _ (dg_pos y)
    rw [← pow_add, show Fintype.card ι - 1 + (k - 1) = Fintype.card ι - k + 2 * (k - 1) by omega, pow_add, pow_mul]
    simp
  have e5 := Finset.sum_congr rfl e1
  rw [← Finset.sum_mul, e2, e3] at e5
  have := hR
  convert_to (-1) ^ (Fintype.card ι - 1) * (∑ z ∈ (rootsBar (minpoly (ZMod g) y)).toFinset,
      labelChar ω (Fintype.card ι) x z * ∏ i ∈ Finset.Ico 1 (Module.finrank (Fbar g)
            (Module.End.eigenspace (Matrix.toLin' (M.map (algebraMap (ZMod g) (Fbar g)))) z)),
          (1 - (g : ℂ) ^ (dg y * i))) = _
  · rw [← hcard, ← hR]
  rw [e5, ← e4]
  ring
end GlobalTheory.GoodCharsCompare
