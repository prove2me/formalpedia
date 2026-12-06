-- Prove2me | solution 1 for Formalism.L2.KerInert.MMOnb.oneCopyOrth_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T20:45:55.353004+00:00
-- url     : https://prove2.me/submissions/ee9ab95d-736a-4e7e-aa50-9d4b46a833cb

import Definitions.hex_d5.hex_b1.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsMMOnb
import Definitions.hex_70.hex_da.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_IsometryLinkageTrivialLevel
import Definitions.hex_a2.hex_24.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_GlobalOrthonormalBasisFour
import Theorems.hex_ba.hex_22.Thm_Formalism_L2_KerInert_MMOnb_hYY_one
import Theorems.hex_77.hex_88.Thm_Formalism_L2_KerInert_MMOnb_mem_one_by_one_lattice_iff
import Theorems.hex_ed.hex_c4.Thm_Formalism_L2_KerInert_MMOnb_trace_natCast_mul
import Theorems.hex_54.hex_81.Thm_Formalism_L2_KerInert_MMOnb_loop
import Theorems.hex_d1.hex_93.Thm_Formalism_BasicNotions_factMMUnimodular
import Theorems.hex_47.hex_8d.Thm_Formalism_ELL_FormalGroupPointsParam_Ev_mul
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_9e.hex_14.Thm_Formalism_FG_InjVAux_Good_mul
import Theorems.hex_17.hex_2f.Thm_Formalism_FG_InjVAux_HasOrd_mul
import Theorems.hex_b2.hex_6e.Thm_Formalism_FG_InvIntVAux_Low_mul
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_5f.hex_1e.Thm_Formalism_G_LogCR_Agree_mul
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_58.hex_0f.Thm_Formalism_HermitianLattices_ExpSeriesBivariate_ExpSeriesAddition_CT_mul
import Theorems.hex_61.hex_81.Thm_Formalism_HermitianLattices_ExpSeriesBivariate_ExpSeriesAddition_Low_mul
import Theorems.hex_16.hex_35.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_FS_Herm4_linInd
import Theorems.hex_12.hex_56.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_G0_herm
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_88.hex_29.Thm_Formalism_L2_Th1_A_IsDer_map_natCast
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_7b.hex_47.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_mul
import Theorems.hex_30.hex_54.Thm_Formalism_L2_Th1_E_AnaSys_Rd_mul
import Theorems.hex_a5.hex_09.Thm_Formalism_L2_Th1_F_EndoZ_T_congr
import Theorems.hex_13.hex_76.Thm_Formalism_L2_Th1_F_TaylorWp_T_mul
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_ba.hex_3d.Thm_Formalism_LT_CoeffP_Bd_mul
import Theorems.hex_b7.hex_dd.Thm_Formalism_LT_InvIntP_Low_mul
import Theorems.hex_88.hex_3a.Thm_Formalism_LT_LTL_Cong_mul
import Theorems.hex_b2.hex_88.Thm_Formalism_LT_LTL_Near_mul
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_0b.hex_cd.Thm_Formalism_MainNotions_GlobalTheoryTheory_ThLink_le
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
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
open scoped BigOperators
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.MMOnb
variable {D : D7}
open Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity Formalism.FrobeniusOrbits
namespace Formalism.L2.KerInert.MMOnb
theorem _root_.solution (hU : UnitVec) : OneCopyOrth := by
  intro D p _ hp hin
  set f := Module.finrank D.host.K D.host.E with hf
  obtain ⟨e, hMp, horth, hdiag⟩ := loop (D := D) hU p hp hin f le_rfl
  choose u hu using hdiag
  have hpp : p.Prime := Fact.out
  have hne : ∀ i, e i ≠ 0 := by
    intro i h0
    have h := (hu i).2.2.2
    rw [h0, zero_mul, map_zero] at h
    have : ((u i : ℚ) : D.host.K) ≠ 0 := Rat.cast_ne_zero.2 (hu i).1.ne'
    exact this h.symm
  have hli : LinearIndependent D.host.K e :=
    FS.Herm4.linInd (G0.herm D) e hne (fun i j hij => horth i j hij)
  have hsp : ⊤ ≤ Submodule.span D.host.K (Set.range e) :=
    le_of_eq (hli.span_eq_top_of_card_eq_finrank' (by rw [Fintype.card_fin])).symm
  let bs : Module.Basis (Fin f) D.host.K D.host.E := Module.Basis.mk hli hsp
  have hbs : ∀ i, bs i = e i := fun i => Module.Basis.mk_apply hli hsp i
  let L : D.host.E →ₗ[D.host.K] Matrix (Fin 1) (Fin 1) D.host.E :=
    { toFun := fun x => Matrix.of fun _ _ => x
      map_add' := fun _ _ => by ext; simp
      map_smul' := fun _ _ => by ext; simp }
  have hLker : LinearMap.ker L = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro x hx
    have := congrArg (fun M : Matrix (Fin 1) (Fin 1) D.host.E => M 0 0) hx
    simpa [L] using this
  refine ⟨f, fun i => Matrix.of fun _ _ => e i, u, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · exact hli.map' L hLker
  · intro i
    obtain ⟨s, hs, hmem⟩ := hMp i
    refine ⟨s, hs, (mem_one_by_one_lattice_iff _).2 ?_⟩
    simpa using hmem
  · intro y hy
    have hy0 : y 0 0 ∈ AAs D := (mem_one_by_one_lattice_iff y).1 hy
    choose s hs hsm using hMp

    have hint : ∀ j, ∃ w : 𝓞 D.host.K, (w : D.host.K) =
        (s j : D.host.K) * Algebra.trace D.host.K D.host.E (y 0 0 * D.host.conj (e j)) := by
      intro j
      have h1 := (factMMUnimodular D.R D.host (y 0 0)).1 hy0 _ (hsm j)
      obtain ⟨w, hw⟩ := h1
      refine ⟨w, ?_⟩
      have e1 : ((w : D.host.K)) = algebraMap (𝓞 D.host.K) D.host.K w := rfl
      have e2 : D.host.conj ((s j : D.host.E) * e j) = (s j : D.host.E) * D.host.conj (e j) := by
        rw [map_mul, map_natCast]
      rw [e1, hw, e2, mul_left_comm, trace_natCast_mul]
    choose w hw using hint
    let n : Fin f → ℕ := fun i => (u i).num.toNat
    have hnZ : ∀ i, ((n i : ℕ) : ℤ) = (u i).num := fun i => Int.toNat_of_nonneg (Rat.num_pos.2 (hu i).1).le
    have hn0 : ∀ i, n i ≠ 0 := by
      intro i h0
      have h1 := hnZ i
      rw [h0, Nat.cast_zero] at h1
      exact (Rat.num_pos.2 (hu i).1).ne h1
    have hncop : ∀ i, Nat.Coprime (n i) p := by
      intro i
      rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hpp]
      intro hd
      apply (hu i).2.1
      rw [← hnZ i]
      exact Int.natCast_dvd_natCast.2 hd
    have hu' : ∀ i, (u i : D.host.K) = (n i : D.host.K) / ((u i).den : D.host.K) := by
      intro i
      have h1 : ((n i : ℚ)) = ((u i).num : ℚ) := by exact_mod_cast hnZ i
      have h2 : (n i : ℚ) / ((u i).den : ℚ) = u i := by rw [h1]; exact Rat.num_div_den (u i)
      conv_lhs => rw [← h2]
      push_cast
      ring
    set S := ∏ j, (s j * n j) with hS
    have hdv : ∀ j, s j * n j ∣ S := fun j => Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
    refine ⟨S, Nat.Coprime.prod_left (fun j _ => Nat.Coprime.mul (hs j) (hncop j)),
      fun j => w j * (((u j).den : ℕ) : 𝓞 D.host.K) * ((S / (s j * n j) : ℕ) : 𝓞 D.host.K), ?_⟩

    have hexp : y 0 0 = ∑ j, bs.repr (y 0 0) j • e j := by
      conv_lhs => rw [← bs.sum_repr (y 0 0)]
      simp only [hbs]
    have hcoef : ∀ j, bs.repr (y 0 0) j * (u j : D.host.K) =
        Algebra.trace D.host.K D.host.E (y 0 0 * D.host.conj (e j)) := by
      intro j
      have h1 := congrArg (fun x => (G0.herm D).hl (e j) x) hexp
      simp only [map_sum, map_smul, smul_eq_mul] at h1
      show _ = (G0.herm D).hl (e j) (y 0 0)
      rw [h1, Finset.sum_eq_single j]
      · show _ = bs.repr (y 0 0) j * G0.hK D (e j) (e j)
        simp only [G0.hK]
        rw [(hu j).2.2.2]
      · intro i _ hij
        show bs.repr (y 0 0) i * G0.hK D (e i) (e j) = 0
        simp only [G0.hK]
        rw [horth i j hij, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    refine Matrix.ext fun a c => ?_
    fin_cases a; fin_cases c
    simp only [Matrix.smul_apply, Matrix.sum_apply, Matrix.of_apply, smul_eq_mul]
    show (S : D.host.E) * y 0 0 = ∑ j, (((w j * (((u j).den : ℕ) : 𝓞 D.host.K) *
      ((S / (s j * n j) : ℕ) : 𝓞 D.host.K) : 𝓞 D.host.K) : D.host.K) : D.host.E) * e j
    conv_lhs => rw [hexp]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Algebra.smul_def, ← mul_assoc]
    congr 1
    show (S : D.host.E) * algebraMap D.host.K D.host.E (bs.repr (y 0 0) j) = algebraMap D.host.K D.host.E
      (((w j * (((u j).den : ℕ) : 𝓞 D.host.K) * ((S / (s j * n j) : ℕ) : 𝓞 D.host.K) : 𝓞 D.host.K)) : D.host.K)
    rw [← map_natCast (algebraMap D.host.K D.host.E) S, ← map_mul]
    congr 1
    have hc : (((w j * (((u j).den : ℕ) : 𝓞 D.host.K) * ((S / (s j * n j) : ℕ) : 𝓞 D.host.K) : 𝓞 D.host.K)) : D.host.K) =
        (w j : D.host.K) * ((u j).den : D.host.K) * ((S / (s j * n j) : ℕ) : D.host.K) := by
      show algebraMap (𝓞 D.host.K) D.host.K _ = _
      rw [map_mul, map_mul, map_natCast, map_natCast]
    have hu0 : (u j : D.host.K) ≠ 0 := Rat.cast_ne_zero.2 (hu j).1.ne'
    have hr : bs.repr (y 0 0) j = Algebra.trace D.host.K D.host.E (y 0 0 * D.host.conj (e j)) / (u j : D.host.K) := by
      rw [← hcoef j]; field_simp
    have hsn : ((S / (s j * n j) : ℕ) : D.host.K) * ((s j : D.host.K) * (n j : D.host.K)) = (S : D.host.K) := by
      rw [← Nat.cast_mul, ← Nat.cast_mul, Nat.div_mul_cancel (hdv j)]
    have hs0 : (s j : D.host.K) ≠ 0 := by
      have : s j ≠ 0 := by
        intro h0; have := hs j; rw [h0, Nat.coprime_zero_left] at this; exact hpp.one_lt.ne' this
      exact_mod_cast this
    have hn0' : (n j : D.host.K) ≠ 0 := by exact_mod_cast hn0 j
    have hd0 : (((u j).den : ℕ) : D.host.K) ≠ 0 := by exact_mod_cast (u j).den_nz
    rw [hc, hw j, hr, hu' j, ← hsn]
    field_simp
  · intro i j hij
    rw [hYY_one]
    exact horth i j hij
  · intro i
    refine ⟨(hu i).1, (hu i).2.1, (hu i).2.2.1, ?_⟩
    rw [hYY_one]
    exact (hu i).2.2.2
end Formalism.L2.KerInert.MMOnb
