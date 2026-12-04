-- Prove2me | solution 1 for GlobalTheory.BaseChars.exists_chars_of_roots
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T22:27:49.026512+00:00
-- url     : https://prove2.me/submissions/34d418b9-5906-4dec-a0ef-c60af6304ffe

import Mathlib
import Definitions.hex_eb.hex_56.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BaseDataEmbeddingConj
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Definitions.hex_16.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ProdAbsNormDivsDvd
import Definitions.hex_43.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCharactersPrescribedValues
import Theorems.hex_45.hex_97.Thm_GlobalTheory_BaseChars_exists_chars_zmod
import Theorems.hex_72.hex_62.Thm_GlobalTheory_BaseChars_eq_of_pow_eq
import Theorems.hex_66.hex_b9.Thm_GlobalTheory_BaseChars_nonempty_equiv_zmod
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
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
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu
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
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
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
open Formalism.BasicNotions NumberField IsDedekindDomain GlobalTheory.Mem
open Formalism.L2.Col
open GlobalTheory GlobalTheory.BaseChars
namespace GlobalTheory.BaseChars
theorem _root_.solution {X : Fields} (Pr : Primes X) (hPr : Pr.Ok) (m : ℕ) (hm : ∀ i, 2 * m < Pr.g i - 1)
    (hz : ∀ i, ∃ z : X.K, IsPrimitiveRoot z (Pr.g i * (Pr.g i - 1)))
    (mu : Fin m → HeightOneSpectrum (𝓞 X.E) → X.Kˣ) (eta : HeightOneSpectrum (𝓞 X.E) → X.Kˣ) :
    ∃ Ch : Chars X Pr m, Ch.Ok ∧ Ch.muVal = mu ∧ Ch.etaVal = eta := by
  classical
  have h0 : ∀ i, ∃ (ψ : AddChar (ZMod (Pr.g i)) X.K) (om : (ZMod (Pr.g i))ˣ →* X.Kˣ),
      ψ 1 ≠ 1 ∧ Function.Injective om := fun i => by
    obtain ⟨z, hz⟩ := hz i
    exact exists_chars_zmod (hPr.g_prime i) hz
  choose ψ om hψ hom using h0
  have hmem : ∀ w : {w // w ∈ Pr.vGs}, ∃ i, w.1 ∈ Pr.vG i := fun w => by
    have h := w.2
    unfold Primes.vGs at h
    rcases Finset.mem_union.1 h with h | h
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
  have hg : Function.Injective Pr.g := by
    intro i j hij
    have := hPr.g_ne
    fin_cases i <;> fin_cases j <;> simp_all
  have h1 : ∀ w : {w // w ∈ Pr.vGs}, ∃ (ψw : AddChar (𝓞 X.E ⧸ w.1.asIdeal) X.K)
      (omw : (𝓞 X.E ⧸ w.1.asIdeal)ˣ →* X.Kˣ), ∀ i, w.1 ∈ Pr.vG i →
      ∃ φ : (𝓞 X.E ⧸ w.1.asIdeal) ≃+* ZMod (Pr.g i), (∀ x, ψw x = ψ i (φ x)) ∧
        ∀ (x : (𝓞 X.E ⧸ w.1.asIdeal)ˣ) (a : (ZMod (Pr.g i))ˣ), φ x = a → omw x = om i a := fun w => by
    obtain ⟨i, hi⟩ := hmem w
    obtain ⟨φ⟩ := nonempty_equiv_zmod (hPr.g_prime i) w.1 (hPr.vG_norm i w.1 hi)
    refine ⟨(ψ i).compAddMonoidHom φ.toAddMonoidHom, (om i).comp (Units.map φ.toMonoidHom), fun i' hi' => ?_⟩
    obtain rfl : i = i' := hg ((hPr.vG_norm i w.1 hi).symm.trans (hPr.vG_norm i' w.1 hi'))
    refine ⟨φ, fun x => rfl, fun x a h => ?_⟩
    rw [MonoidHom.comp_apply]
    congr 1
    exact Units.ext h
  choose ψw omw hw using h1
  refine ⟨⟨ψw, fun j w => omw w ^ (2 * (j.1 + 1)), mu, eta⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, rfl, rfl⟩
  · intro w h
    obtain ⟨i, hi⟩ := hmem w
    obtain ⟨φ, h1, -⟩ := hw w i hi
    apply hψ i
    rw [← map_one φ, ← h1]
    exact DFunLike.congr_fun h 1
  · intro w j j' h
    obtain ⟨i, hi⟩ := hmem w
    obtain ⟨φ, -, h2⟩ := hw w i hi
    have hj := j.2
    have hj' := j'.2
    have hmi := hm i
    have h3 : 2 * (j.1 + 1) = 2 * (j'.1 + 1) := by
      refine eq_of_pow_eq (hPr.g_prime i) (hom i) (by omega) (by omega) fun a => ?_
      rw [← h2 (Units.map φ.symm.toMonoidHom a) a (φ.apply_symm_apply _)]
      exact DFunLike.congr_fun h _
    exact Fin.ext (by omega)
  · intro i w w' hi hi' j a x x' hx hx'
    obtain ⟨φ, -, h2⟩ := hw w i hi
    obtain ⟨φ', -, h2'⟩ := hw w' i hi'
    show omw w x ^ _ = omw w' x' ^ _
    rw [h2 x (Units.map φ.toMonoidHom x) rfl, h2' x' (Units.map φ.toMonoidHom x)]
    show φ' x' = φ x
    rw [hx, hx', map_intCast, map_intCast]
  · intro i w w' hi hi' a
    obtain ⟨φ, h1, -⟩ := hw w i hi
    obtain ⟨φ', h1', -⟩ := hw w' i hi'
    show ψw w _ = ψw w' _
    rw [h1, h1', map_intCast φ, map_intCast φ']
  · intro i
    refine ⟨om i, hom i, fun w hi j a x hx => ?_⟩
    haveI := Fact.mk (hPr.g_prime i)
    obtain ⟨φ, -, h2⟩ := hw w i hi
    show omw w x ^ _ = _
    rw [h2 x a (by rw [hx, map_natCast, ZMod.natCast_zmod_val])]
end GlobalTheory.BaseChars
