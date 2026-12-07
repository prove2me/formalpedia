-- Prove2me | solution 2 for GlobalTheory.SgGlob.LocModel.exists_model
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T12:22:34.919796+00:00
-- url     : https://prove2.me/submissions/6269190e-3548-4d2d-8a23-d9a86a30e3ff

import Mathlib
import Definitions.hex_6e.hex_d2.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PsiEDef
import Definitions.hex_b0.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsContinuousPadic
import Definitions.hex_26.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIrreducible
import Definitions.hex_03.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NegOneNormFromCmFieldFiniteAdeles
import Definitions.hex_e8.hex_21.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsHaarSplit
import Theorems.hex_2a.hex_37.Thm_GlobalTheory_SgGlob_LocModel_int_algebraMap
import Theorems.hex_83.hex_5c.Thm_GlobalTheory_SgGlob_LocModel_IsUnitGen_cj_cj
import Theorems.hex_3e.hex_18.Thm_GlobalTheory_SgGlob_LocModel_IsUnitGen_cj_fix
import Theorems.hex_64.hex_ef.Thm_GlobalTheory_SgGlob_LocModel_IsUnitGen_reduced
import Theorems.hex_3b.hex_73.Thm_GlobalTheory_SgGlob_LocModel_IsUnitGen_trace_dual
import Theorems.hex_61.hex_cb.Thm_GlobalTheory_SgGlob_LocModel_IsUnitGen_unram
import Theorems.hex_18.hex_cd.Thm_GlobalTheory_SgGlob_LocModel_isOpen_coord
import Theorems.hex_a5.hex_2c.Thm_GlobalTheory_SgGlob_LocModel_exists_haar
import Theorems.hex_44.hex_ae.Thm_GlobalTheory_SgGlob_LocModel_continuous_char
import Theorems.hex_be.hex_b7.Thm_GlobalTheory_SgGlob_LocModel_exists_de
import Theorems.hex_4a.hex_94.Thm_GlobalTheory_SgGlob_LocModel_IsUnitGen_exists_coord
import Theorems.hex_d3.hex_a6.Thm_GlobalTheory_SgGlob_LocModel_exists_splitG
import Theorems.hex_5d.hex_61.Thm_GlobalTheory_SgGlob_LocModel_exists_haar_split
import Theorems.hex_93.hex_1d.Thm_GlobalTheory_SgGlob_LocModel_psiE_eq_one_iff
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_20.hex_6c.Thm_Formalism_MainNotions_StandardLattice_cj_cj
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_be.hex_bc.Thm_GlobalTheory_SelfDualGenus_exists_coord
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
import Theorems.hex_e4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_add
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_fd.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_eq_zero
import Theorems.hex_6f.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_intCast
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_b2.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_neg
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_c7.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_sub
import Theorems.hex_1d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_zero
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
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.LocalLattice.hermPairing_apply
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
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_add
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_eq_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_intCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_neg
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_sub
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_zero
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
open ValuativeRel IsDedekindDomain NumberField Formalism.MainNotions.S.Loc MeasureTheory
open GlobalTheory GlobalTheory.SgGlob GlobalTheory.SgGlob.LocModel
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {sig : E →ₐ[F] E}
  {p : HeightOneSpectrum (𝓞 F)} (A : LocAt F E sig p)
namespace GlobalTheory.SgGlob.LocModel
theorem _root_.solution {θ : A.Ep} {t n : A.Fp} (h : IsUnitGen A.cj θ t n) :
    ∃ (M : Model A.Fp A.Ep) (de : A.Fp), M.OK ∧ de ≠ 0 ∧
      (∀ x : A.Fp, (haveI := A.ellPrime;
        ∀ y ∈ 𝒪[A.Fp], ‖Algebra.trace ℚ_[resChar p] A.Fp (x * y)‖ ≤ 1) ↔ de * x ∈ 𝒪[A.Fp]) ∧
      M.L.cj = A.cj ∧ (∀ y, M.L.psi0 y = A.psiE (-(algebraMap A.Fp A.Ep de⁻¹ * y))) ∧
      (M.split.isSome ↔ A.split.isSome) ∧
      ∀ G : SplitG M.L, M.split = some G →
        (G.q : A.Fp) = (resChar p : A.Fp) ∧ ∃ S, A.split = some S ∧ S.e = G.e := by
  haveI := A.ellPrime
  haveI := A.lf
  haveI := A.char0
  haveI := A.top
  haveI := A.borel
  haveI := A.qlFin
  haveI : IsTopologicalAddGroup A.Ep := IsModuleTopology.topologicalAddGroup A.Fp A.Ep
  obtain ⟨de, hde, hgen⟩ := exists_de (K := A.Fp) (resChar p) A.qlCont
  let ψ : AddChar A.Ep ℂ :=
    A.psiE.compAddMonoidHom (-(AddMonoidHom.mulLeft (algebraMap A.Fp A.Ep de⁻¹)))
  have hψ : ∀ y, ψ y = A.psiE (-(algebraMap A.Fp A.Ep de⁻¹ * y)) := fun _ => rfl
  have hψ1 : ∀ y, ψ y = 1 ↔ ‖Algebra.trace ℚ_[resChar p] A.Fp (de⁻¹ * Algebra.trace A.Fp A.Ep y)‖ ≤ 1 := by
    intro y
    rw [hψ, psiE_eq_one_iff, map_neg, map_neg, norm_neg, ← Algebra.smul_def, map_smul, smul_eq_mul]
  have hdual : ∀ x : A.Ep, (∀ y ∈ A.O, ψ (x * y) = 1) ↔ x ∈ A.O := by
    intro x
    rw [A.O_def, ← h.trace_dual A.rank]
    constructor
    · intro hx y hy
      have := (hgen (de⁻¹ * Algebra.trace A.Fp A.Ep (x * y))).1 fun c hc => by
        have h2 := (hψ1 _).1 (hx (algebraMap A.Fp A.Ep c * y) ((A.O_def _).2 ((int_algebraMap hc).mul hy)))
        rw [mul_left_comm, ← Algebra.smul_def, map_smul, smul_eq_mul] at h2
        convert h2 using 3
        ring
      rwa [mul_inv_cancel_left₀ hde] at this
    · intro hx y hy
      rw [hψ1]
      have := (hgen (de⁻¹ * Algebra.trace A.Fp A.Ep (x * y))).2 (by
        rw [mul_inv_cancel_left₀ hde]; exact hx y ((A.O_def y).1 hy)) 1 (one_mem _)
      rwa [mul_one] at this
  obtain ⟨f, hf⟩ := h.exists_coord
  have hfO : ∀ x, x ∈ (A.O : Set A.Ep) ↔ (f x).1 ∈ 𝒪[A.Fp] ∧ (f x).2 ∈ 𝒪[A.Fp] := fun x =>
    (A.O_def x).trans (hf x)
  let L : LocE A.Fp A.Ep :=
    { cj := A.cj
      cj_cj := h.cj_cj
      cj_fix := h.cj_fix
      free := A.free
      rank := A.rank
      reduced := h.reduced
      top := A.top
      O := A.O
      O_def := A.O_def
      unram := fun ϖ hϖ x hx => h.unram A.O A.O_def ϖ hϖ.prime x hx
      psi0 := ψ
      local_additive_char_continuous := continuous_char ψ A.O (isOpen_coord f _ hfO) A.O.zero_mem fun x hx => by
        simpa using (hdual x).2 hx 1 A.O.one_mem
      local_additive_char_conj := fun y => by
        have e : A.cj y = y + (A.cj y - y) := by ring
        have : ψ (A.cj y - y) = 1 := by
          rw [hψ1, map_sub, Algebra.trace_eq_of_algEquiv A.cj]; simp
        rw [e, AddChar.map_add_eq_mul, this, mul_one]
      additive_character_dual_ring := hdual }
  cases hS : A.split with
  | none =>
    obtain ⟨μ, h1, h2, h3⟩ := exists_haar f _ hfO
    exact ⟨⟨L, none, μ⟩, de, ⟨A.lf, A.char0, A.borel, h1, h2, h3⟩, hde, hgen, rfl, hψ, by simp,
      fun G hG => by cases hG⟩
  | some S =>
    obtain ⟨G, hG1, hG2⟩ := exists_splitG L S
    obtain ⟨μ, hμ⟩ := exists_haar_split L G
    refine ⟨⟨L, some G, μ⟩, de, ⟨A.lf, A.char0, A.borel, hμ⟩, hde, hgen, rfl, hψ, by simp, fun G' hG' => ?_⟩
    obtain rfl : G = G' := Option.some.inj hG'
    exact ⟨by rw [hG2]; exact S.q_eq, S, rfl, hG1.symm⟩
end GlobalTheory.SgGlob.LocModel
