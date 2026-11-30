-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.KTypeCone.first_summand_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T18:50:45.745866+00:00
-- url     : https://prove2.me/submissions/488fd461-c424-4194-88dd-75fe10188e8b

import Mathlib
import Definitions.hex_03.hex_ee.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_MuQMemHarmSet
import Definitions.hex_a5.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RealKTypesInCone
import Theorems.hex_a1.hex_64.Thm_GlobalTheory_CompanionTheory_KTypeCone_proj_highest
import Theorems.hex_83.hex_b9.Thm_GlobalTheory_CompanionTheory_KTypeCone_dsum_fst
import Theorems.hex_fc.hex_5e.Thm_GlobalTheory_CompanionTheory_KTypeCone_dsum_snd
import Theorems.hex_07.hex_0e.Thm_GlobalTheory_CompanionTheory_KTypeCone_dsum_mk
import Theorems.hex_5c.hex_22.Thm_GlobalTheory_CompanionTheory_KTypeCone_kF_sumF
import Theorems.hex_4d.hex_b7.Thm_GlobalTheory_CompanionTheory_KTypeCone_hwSp_mk
import Theorems.hex_9b.hex_a9.Thm_GlobalTheory_CompanionTheory_KTypeCone_kpair_mem
import Theorems.hex_6d.hex_76.Thm_GlobalTheory_CompanionTheory_KTypeCone_exists_adj
import Theorems.hex_ef.hex_c1.Thm_GlobalTheory_CompanionTheory_KTypeCone_genN_stable
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_d7.hex_9e.Thm_GlobalTheory_IndefiniteRowSideFullHecke_InvariantRadonFibre_fibreIntegral_mk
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
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.AdelicU.heightGL_one
attribute [local simp] GlobalTheory.AdelicU.height_one
attribute [local simp] GlobalTheory.AdelicU.infEmb_tmul
attribute [local simp] GlobalTheory.IndefiniteRowSideFullHecke.InvariantRadonFibre.fibreIntegral_mk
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


attribute [local simp] GlobalTheory.CompanionTheory.KTypeCone.dsum_fst
attribute [local simp] GlobalTheory.CompanionTheory.KTypeCone.dsum_snd

set_option autoImplicit false
noncomputable section
open Matrix Finset
open scoped InnerProductSpace ComplexConjugate
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.KTypeCone
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD
open Formalism.REAL (GlRel KHighest)
variable {n : ℕ} {V W : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W]
local notation "𝐘" => WithLp 2 (V × W)
namespace GlobalTheory.CompanionTheory.KTypeCone
theorem _root_.solution {E1 E2 : Fin n → Fin n → Module.End ℂ V} {F1 F2 : Fin n → Fin n → Module.End ℂ W}
    (hp : IsPair E1 E2)
    (hunit : ∀ a b (x y : 𝐘), ⟪kF (sumF E1 F1) (sumF E2 F2) a b x, y⟫_ℂ = ⟪x, kF (sumF E1 F1) (sumF E2 F2) b a y⟫_ℂ)
    (hloc : ∀ y : 𝐘, ∃ S : Submodule ℂ 𝐘, FiniteDimensional ℂ S ∧ y ∈ S ∧
      ∀ a b, ∀ w ∈ S, kF (sumF E1 F1) (sumF E2 F2) a b w ∈ S)
    {μ : Fin n → ℝ} {v : V} {f : W} (hv : v ∈ hwSp E1 E2 μ) (hf : f ≠ 0)
    (hmult : ∀ w ∈ hwSp (sumF E1 F1) (sumF E2 F2) μ, w ∈ genN (pairAlg E1 E2 F1 F2) (WithLp.toLp 2 (v, f)) →
      ∃ c : ℂ, w = c • (WithLp.toLp 2 (v, f) : 𝐘))
    {u : V} (hu : (WithLp.toLp 2 (u, 0) : 𝐘) ∈ genN (pairAlg E1 E2 F1 F2) (WithLp.toLp 2 (v, f))) : u = 0 := by
  set N := genN (pairAlg E1 E2 F1 F2) (WithLp.toLp 2 (v, f) : 𝐘) with hN
  let N0 : Submodule ℂ 𝐘 := N ⊓ LinearMap.ker sndL
  have hK0 : ∀ a b, ∀ y ∈ N0, kF (sumF E1 F1) (sumF E2 F2) a b y ∈ N0 := by
    intro a b y hy
    rw [kF_sumF]
    refine ⟨genN_stable (kpair_mem a b) hy.1, ?_⟩
    have h0 : y.ofLp.2 = 0 := hy.2
    show (kF F1 F2 a b) y.ofLp.2 = 0
    rw [h0, map_zero]
  have key : ∀ u' : V, (WithLp.toLp 2 (u', 0) : 𝐘) ∈ N → ⟪u', v⟫_ℂ = 0 := by
    intro u' hu'
    obtain ⟨S', hfd, hmem, hst⟩ := hloc (WithLp.toLp 2 (u', 0))
    haveI := hfd
    let S : Submodule ℂ 𝐘 := S' ⊓ N0
    haveI : FiniteDimensional ℂ S := Submodule.finiteDimensional_inf_left S' N0
    haveI : CompleteSpace S := FiniteDimensional.complete ℂ S
    have hSst : ∀ a b, ∀ w ∈ S, kF (sumF E1 F1) (sumF E2 F2) a b w ∈ S := fun a b w hw =>
      ⟨hst a b w hw.1, hK0 a b w hw.2⟩
    obtain ⟨p, hpS, r, hr, e⟩ := S.exists_add_mem_mem_orthogonal (WithLp.toLp 2 (v, 0) : 𝐘)
    have hph : p ∈ hwSp (sumF E1 F1) (sumF E2 F2) μ :=
      proj_highest hunit hSst (hwSp_mk hv (Submodule.zero_mem _)) hpS hr e
    obtain ⟨c, hc⟩ := hmult p hph hpS.2.1
    have hp0 : p.ofLp.2 = 0 := hpS.2.2
    have hcf : c • f = 0 := by
      rw [hc] at hp0
      exact hp0
    have hc0 : c = 0 := (smul_eq_zero.1 hcf).resolve_right hf
    have hpz : p = 0 := by rw [hc, hc0, zero_smul]
    have hre : r = WithLp.toLp 2 (v, 0) := by rw [e, hpz, zero_add]
    have h := (Submodule.mem_orthogonal _ _).1 hr (WithLp.toLp 2 (u', 0))
      ⟨hmem, hu', show (0 : W) = 0 from rfl⟩
    rw [hre, WithLp.prod_inner_apply] at h
    simpa using h
  obtain ⟨p, hpA, hpe⟩ := hu
  have hpv : p.1 v = u := congrArg (fun z : 𝐘 => z.ofLp.1) hpe
  obtain ⟨q, hq, hadj⟩ := exists_adj hp hpA
  have hqu : (WithLp.toLp 2 (q.1 u, 0) : 𝐘) ∈ N := by
    have h := genN_stable (z := (WithLp.toLp 2 (v, f) : 𝐘)) hq (show (WithLp.toLp 2 (u, 0) : 𝐘) ∈ N from ⟨p, hpA, hpe⟩)
    rw [dsum_mk, map_zero] at h
    exact h
  have h1 : ⟪u, u⟫_ℂ = 0 := by
    calc ⟪u, u⟫_ℂ = ⟪p.1 v, u⟫_ℂ := by rw [hpv]
      _ = ⟪v, q.1 u⟫_ℂ := hadj v u
      _ = 0 := by rw [← inner_conj_symm, key _ hqu, map_zero]
  exact inner_self_eq_zero (𝕜 := ℂ).1 h1
end GlobalTheory.CompanionTheory.KTypeCone
