-- Prove2me | solution 1 for Formalism.L2.KerInert.FrLocB.local_orthonormal_basis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-05T22:24:43.181265+00:00
-- url     : https://prove2.me/submissions/9d88be0b-0563-435e-864d-27d931366e79

import Definitions.hex_4c.hex_e7.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsFrONB
import Definitions.hex_d4.hex_df.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntBasis
import Definitions.hex_70.hex_da.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_IsometryLinkageTrivialLevel
import Definitions.hex_8b.hex_a2.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PSelfDual
import Definitions.hex_a8.hex_cd.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_FrLocB
import Theorems.hex_f4.hex_5a.Thm_Formalism_L2_KerInert_FrLocB_isInt_cast
import Theorems.hex_e7.hex_0b.Thm_Formalism_L2_KerInert_FrLocB_intAt_det
import Theorems.hex_53.hex_5e.Thm_Formalism_L2_KerInert_FrLocB_norm_le_of_intAt
import Theorems.hex_0b.hex_b2.Thm_Formalism_L2_KerInert_FrLocB_ne_zero_of_coprime
import Theorems.hex_bc.hex_4b.Thm_Formalism_L2_KerInert_FrLocB_mem_one_by_one_lattice_iff
import Theorems.hex_ab.hex_c4.Thm_Formalism_L2_KerInert_FrLocB_exists_basis
import Theorems.hex_42.hex_a6.Thm_Formalism_L2_KerInert_FrLocB_hK_symm
import Theorems.hex_25.hex_7d.Thm_Formalism_L2_KerInert_FrLocB_hK_smul_left
import Theorems.hex_00.hex_ac.Thm_Formalism_L2_KerInert_FrLocB_hK_sum_smul_right
import Theorems.hex_cf.hex_e1.Thm_Formalism_L2_KerInert_FrLocB_hK_smul_right
import Theorems.hex_b7.hex_ce.Thm_Formalism_L2_KerInert_FrLocB_cK_nat
import Theorems.hex_2b.hex_48.Thm_Formalism_L2_KerInert_FrLocB_cK_int
import Theorems.hex_1d.hex_a1.Thm_Formalism_L2_KerInert_FrLocB_hK_of_mem
import Theorems.hex_44.hex_ef.Thm_Formalism_L2_KerInert_FrLocB_lamC_phi
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_f5.hex_7f.Thm_Formalism_HC_HostRaw_conj_conj
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_e0.hex_50.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_CU_conj_conj
import Theorems.hex_1f.hex_48.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_CU_emb_conj
import Theorems.hex_ea.hex_ca.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_FL_emb_conj
import Theorems.hex_94.hex_68.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_FL_sum_tau_trace
import Theorems.hex_51.hex_bd.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_SD_mm_unimod
import Theorems.hex_f6.hex_09.Thm_Formalism_L2_KerInert_IntegralOrthonormalChange_lamC_embT
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_88.hex_29.Thm_Formalism_L2_Th1_A_IsDer_map_natCast
import Theorems.hex_d1.hex_bd.Thm_Formalism_L2_Th1_A_IsDer_map_one
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_a5.hex_09.Thm_Formalism_L2_Th1_F_EndoZ_T_congr
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_24.hex_4b.Thm_P2M_Formalism_BasicNotions_Examples__Tame_Near_congr_94ffc6fcca87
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
attribute [local simp] Formalism.L2.Th1.A.IsDer.toDerivation_apply
attribute [local simp] Formalism.L2.Th1.A.dLDR_apply
attribute [local simp] Formalism.L2.Th1.A.dLD_apply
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
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.FrLocB
open NumberField
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity
namespace Formalism.L2.KerInert.FrLocB
theorem _root_.solution : LocBasisMM := by
  classical
  intro D p _ hp5 hin lam
  obtain ⟨b, hli, hspan, hmem, S, hS, hsp⟩ := exists_basis D p
  let bm : Fin (Fintype.card D.what₂.Tau) → Matrix (Fin 1) (Fin 1) D.host.E := fun m => Matrix.of fun _ _ => b m
  let G : Matrix (Fin (Fintype.card D.what₂.Tau)) (Fin (Fintype.card D.what₂.Tau)) D.host.K := Matrix.of fun m k => G0.hK D (b m) (b k)
  have hmemE : ∀ i, ∃ s : ℕ, Nat.Coprime s p ∧ (s : D.host.E) * b i ∈ AAs D := by
    intro i
    obtain ⟨s, hs, h⟩ := hmem i
    exact ⟨s, hs, by simpa [Algebra.smul_def] using h⟩

  have hLoc : LocBasis D p (YYl D (Formalism.MainNotions.StandardLatticesGL3.stdL D 1) (Formalism.MainNotions.StandardLatticesGL3.stdL D 1)) bm := by
    refine ⟨?_, ?_, ?_⟩
    · rw [Fintype.linearIndependent_iff]
      intro g hg i
      have h0 := congrFun (congrFun hg 0) 0
      simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.zero_apply, bm, Matrix.of_apply] at h0
      exact Fintype.linearIndependent_iff.1 hli g h0 i
    · intro i
      obtain ⟨s, hs, h⟩ := hmemE i
      refine ⟨s, hs, (mem_one_by_one_lattice_iff _).2 ?_⟩
      simpa [bm] using h
    · intro y hy
      obtain ⟨c, hc⟩ := hsp _ ((mem_one_by_one_lattice_iff y).1 hy)
      refine ⟨S, hS, c, ?_⟩
      refine Matrix.ext fun i j => ?_
      fin_cases i; fin_cases j
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, bm, Matrix.of_apply]
      rw [Algebra.smul_def, map_natCast] at hc
      simp only [Algebra.smul_def] at hc
      exact hc

  have hGint : ∀ m k, IntAt p (G m k) := by
    intro m k
    obtain ⟨s, hs, h1⟩ := hmemE m
    obtain ⟨t, ht, h2⟩ := hmemE k
    refine ⟨s * t, Nat.Coprime.mul_left hs ht, ?_⟩
    have := hK_of_mem D h1 h2
    rw [show (s : D.host.E) * b m = (s : D.host.K) • b m from by rw [Algebra.smul_def, map_natCast],
      show (t : D.host.E) * b k = (t : D.host.K) • b k from by rw [Algebra.smul_def, map_natCast],
      hK_smul_left, hK_smul_right, cK_nat] at this
    have e : ((s * t : ℕ) : D.host.K) * G m k = (s : D.host.K) * ((t : D.host.K) * G0.hK D (b m) (b k)) := by
      simp only [G, Matrix.of_apply]; rw [Nat.cast_mul]; ring
    rw [e]; exact isInt_cast this

  let bK : Module.Basis (Fin (Fintype.card D.what₂.Tau)) D.host.K D.host.E := Module.Basis.mk hli hspan
  have hB := traceForm_nondegenerate D.host.K D.host.E
  let z := (Algebra.traceForm D.host.K D.host.E).dualBasis hB bK
  let w : Fin (Fintype.card D.what₂.Tau) → D.host.E := fun n => D.host.conj (z n)
  have hw : ∀ m n, G0.hK D (b m) (w n) = if m = n then 1 else 0 := by
    intro m n
    have h1 := LinearMap.BilinForm.apply_dualBasis_left hB bK n m
    rw [Algebra.traceForm_apply, Module.Basis.mk_apply] at h1
    show Algebra.trace D.host.K D.host.E (b m * D.host.conj (D.host.conj (z n))) = _
    rw [CU.conj_conj, mul_comm, h1]
  have hwS : ∀ n, (S : D.host.K) • w n ∈ AAs D := by
    intro n
    rw [SD.mm_unimod]
    intro y hy
    obtain ⟨c, hc⟩ := hsp y hy
    have e1 : G0.hK D ((S : D.host.K) • w n) y = G0.cK D (c n) := by
      rw [hK_smul_left, ← cK_nat D S]
      have e2 : G0.cK D (S : D.host.K) * G0.hK D (w n) y = G0.hK D (w n) ((S : D.host.K) • y) := by
        rw [hK_smul_right]
      rw [e2, hc, hK_sum_smul_right]
      rw [Finset.sum_eq_single n]
      · rw [hK_symm, hw, if_pos rfl, map_one, mul_one]
      · intro i _ hi
        rw [hK_symm, hw, if_neg hi, map_zero, mul_zero]
      · intro h; exact absurd (Finset.mem_univ n) h
    show G0.hK D ((S : D.host.K) • w n) y ∈ _
    rw [e1]
    exact ⟨⟨G0.cK D (c n), isInt_cast (cK_int D (isInt_cast (c n).2))⟩, rfl⟩
  choose c' hc' using fun n => hsp _ (hwS n)
  have hSS : ((S : D.host.K) * S) ≠ 0 := by
    have : (S : D.host.K) ≠ 0 := by exact_mod_cast ne_zero_of_coprime p hS
    exact mul_ne_zero this this
  let H : Matrix (Fin (Fintype.card D.what₂.Tau)) (Fin (Fintype.card D.what₂.Tau)) D.host.K := Matrix.of fun n k => ((c' n k : D.host.K)) / ((S : D.host.K) * S)
  have hwH : ∀ n, w n = ∑ k, H n k • b k := by
    intro n
    have e := hc' n
    rw [smul_smul] at e
    calc w n = ((S : D.host.K) * S)⁻¹ • (((S : D.host.K) * S) • w n) := by
          rw [smul_smul, inv_mul_cancel₀ hSS, one_smul]
      _ = ∑ k, H n k • b k := by
          rw [e, Finset.smul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [smul_smul]
          congr 1
          simp only [H, Matrix.of_apply]
          rw [div_eq_inv_mul]
  let Hc : Matrix (Fin (Fintype.card D.what₂.Tau)) (Fin (Fintype.card D.what₂.Tau)) D.host.K := Matrix.of fun k n => G0.cK D (H n k)
  have hGH : G * Hc = 1 := by
    refine Matrix.ext fun m n => ?_
    rw [Matrix.mul_apply, Matrix.one_apply, ← hw m n, hwH n, hK_sum_smul_right]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [G, Hc, Matrix.of_apply]
    ring
  have hHint : ∀ k n, IntAt p (Hc k n) := by
    intro k n
    refine ⟨S * S, Nat.Coprime.mul_left hS hS, ?_⟩
    have e : ((S * S : ℕ) : D.host.K) * Hc k n = G0.cK D ((c' n k : D.host.K)) := by
      simp only [Hc, H, Matrix.of_apply]
      rw [← cK_nat D (S * S), ← map_mul]
      congr 1
      rw [Nat.cast_mul]
      have hS1 : (S : D.host.K) ≠ 0 := by exact_mod_cast ne_zero_of_coprime p hS
      field_simp
    rw [e]
    exact isInt_cast (cK_int D (isInt_cast (c' n k).2))

  have hdet : G.det * Hc.det = 1 := by rw [← Matrix.det_mul, hGH, Matrix.det_one]
  let ψ : D.host.K →+* ℂ_[p] := lam.comp ((phiQ D).comp (algebraMap D.host.K D.host.E))
  have hn1 : ‖ψ G.det‖ = 1 := by
    have h1 := norm_le_of_intAt p ψ (intAt_det p G hGint)
    have h2 := norm_le_of_intAt p ψ (intAt_det p Hc hHint)
    have h3 : ‖ψ G.det‖ * ‖ψ Hc.det‖ = 1 := by rw [← norm_mul, ← map_mul, hdet, map_one, norm_one]
    nlinarith [norm_nonneg (ψ G.det), norm_nonneg (ψ Hc.det)]
  refine ⟨bm, hLoc, ?_, ?_⟩
  · have e : (Matrix.of fun m n => lamC lam (D.host.φ₀ ((hYY D (bm m) (bm n) : D.host.K) : D.host.E))) =
        ψ.mapMatrix G := by
      ext m n
      simp only [Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply, G, ψ, RingHom.comp_apply, lamC_phi]
      congr 3
      unfold hYY G0.hK
      simp [bm]
    rw [e, ← RingHom.map_det]
    exact hn1
  ·
    let e := Fintype.equivFin D.what₂.Tau
    let N : Matrix D.what₂.Tau D.what₂.Tau ℂ := Matrix.of fun τ τ' => embT D τ (b (e τ'))
    have hGN : (D.host.φ₀.comp (algebraMap D.host.K D.host.E)).mapMatrix (G.submatrix e e) =
        N.transpose * N.map (starRingEnd ℂ) := by
      ext τ₁ τ₂
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.submatrix_apply, RingHom.comp_apply,
        Matrix.mul_apply, Matrix.transpose_apply, N, G, Matrix.of_apply]
      show D.host.φ₀ ((Algebra.trace D.host.K D.host.E (b (e τ₁) * D.host.conj (b (e τ₂))) : D.host.K) : D.host.E) = _
      rw [← FL.sum_tau_trace]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [map_mul, CU.emb_conj]
    have hGne : G.det ≠ 0 := by
      intro h0; rw [h0, zero_mul] at hdet; exact zero_ne_one hdet
    have hNne : N.det ≠ 0 := by
      intro h0
      have h1 := congrArg Matrix.det hGN
      rw [← RingHom.map_det, Matrix.det_submatrix_equiv_self, Matrix.det_mul, Matrix.det_transpose, h0, zero_mul] at h1
      exact hGne ((map_eq_zero_iff _ (D.host.φ₀.comp (algebraMap D.host.K D.host.E)).injective).1 h1)
    let NQ : Matrix D.what₂.Tau D.what₂.Tau Qbar := Matrix.of fun τ τ' => IntegralOrthonormalChange.embQ D τ (b (e τ'))
    have hNQ : (algebraMap Qbar ℂ).mapMatrix NQ = N := by
      ext τ τ'; rfl
    have hNQne : NQ.det ≠ 0 := by
      intro h0
      apply hNne
      rw [← hNQ, ← RingHom.map_det, h0, map_zero]
    have e2 : (Matrix.of fun (τ τ' : D.what₂.Tau) =>
        lamC lam (embT D τ (bm (Fintype.equivFin D.what₂.Tau τ') 0 0))) = lam.mapMatrix NQ := by
      ext τ τ'
      simp only [Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply, bm, NQ]
      exact IntegralOrthonormalChange.lamC_embT D lam τ _
    rw [e2, ← RingHom.map_det]
    exact (map_ne_zero lam).2 hNQne
end Formalism.L2.KerInert.FrLocB
