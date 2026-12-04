-- Prove2me | solution 1 for GlobalTheory.EX.HostExist.exists_hostGood
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T07:10:37.025264+00:00
-- url     : https://prove2.me/submissions/2feeb1e2-8e87-4156-a3a2-c87ba30fcf98

import Mathlib
import Definitions.hex_e5.hex_56.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmIface
import Definitions.hex_78.hex_6c.Def_Formalism_SharpRestriction_InertJacobiLevels_HostFam
import Definitions.hex_9b.hex_3e.Def_Formalism_LocalToGlobal_GlobalTheory_IsResidueClassZero
import Definitions.hex_44.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_SmallOrderPrimes
import Definitions.hex_52.hex_12.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_PairRowIffQdRows
import Definitions.hex_9e.hex_c5.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_DisjointExceptional
import Definitions.hex_ce.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ThinScalesIffHostBound
import Definitions.hex_20.hex_27.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LogCondLeThree
import Definitions.hex_ad.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ScalePolynomialQuantitiesComparison
import Definitions.hex_71.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExplicitRanksBasicBoundsLargeScale
import Definitions.hex_31.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsThinPrimeSetStatement
import Definitions.hex_d2.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsTwoLargeNormOnePrimesStatement
import Definitions.hex_73.hex_14.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsPrimesInProgressionBoundedStatement
import Definitions.hex_a8.hex_04.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NormOnePrimeElementsStatement
import Definitions.hex_f9.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NcardPrimesOverOfStabilizer
import Definitions.hex_6b.hex_84.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_KroneckerTwoNegEqJacobiSymTwo
import Definitions.hex_dc.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsRanksRankValFrame
import Definitions.hex_be.hex_3c.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_NonemptyFieldAxiomsCyclicPow
import Definitions.hex_67.hex_22.Def_Development_AutomorphicArithmetic_EvenBoxes_BoxBoundForHost
import Definitions.hex_3d.hex_54.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_HostExistenceOfChoices
import Theorems.hex_8c.hex_da.Thm_GlobalTheory_EX_HostExist_kronSym_of_odd
import Theorems.hex_4c.hex_8c.Thm_GlobalTheory_EX_HostExist_abs_dlogH_le
import Theorems.hex_0e.hex_d9.Thm_GlobalTheory_EX_HostExist_exists_host
import Theorems.hex_01.hex_a3.Thm_GlobalTheory_EX_HostExist_log_le_rpow_eventually
import Theorems.hex_10.hex_bc.Thm_GlobalTheory_EX_HostExist_qd_big
import Theorems.hex_f4.hex_55.Thm_GlobalTheory_EX_HostExist_cond_pow_lt
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_b6.hex_fc.Thm_Formalism_HC_cyclicFrame_index
import Theorems.hex_7e.hex_72.Thm_Formalism_HC_frameCyc_h_injective
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_40.hex_29.Thm_GlobalTheory_EX_BoxH_realBox
import Theorems.hex_b1.hex_2d.Thm_GlobalTheory_EX_BoxW_realBox
import Theorems.hex_68.hex_63.Thm_GlobalTheory_EX_PairWin_rpow_ez_le
import Theorems.hex_11.hex_b7.Thm_GlobalTheory_EX_modRow_of_rowq
import Theorems.hex_3f.hex_98.Thm_GlobalTheory_EX_mod_lcm_of_mod_mul
import Theorems.hex_04.hex_d7.Thm_GlobalTheory_EX_mod_of_mod_lcm
import Theorems.hex_4d.hex_a3.Thm_GlobalTheory_EX_pairRow_iff_rowq
import Theorems.hex_ac.hex_8c.Thm_GlobalTheory_EX_pairWin_self
import Theorems.hex_ba.hex_5c.Thm_GlobalTheory_HostSplit_ncard_placesOver
import Theorems.hex_b7.hex_7d.Thm_GlobalTheory_HostSplit_split_of_one_mod
import Theorems.hex_9a.hex_a9.Thm_GlobalTheory_T_exists_noRel_finset_card_ge
import Theorems.hex_11.hex_97.Thm_GlobalTheory_T_exists_primes_in_progression_bounded
import Theorems.hex_ef.hex_10.Thm_GlobalTheory_T_exists_two_large_norm_one_primes
import Theorems.hex_66.hex_ac.Thm_GlobalTheory_T_norm_one_prime_elements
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
import Theorems.hex_3b.hex_7d.Thm_UpperTheory_box_bound_for_host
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
open Formalism.BasicNotions Formalism.BasicNotions.LevelStarExponents Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.GlobalTheoryTheory GlobalTheory.EX NumberField
open GlobalTheory GlobalTheory.EX GlobalTheory.EX.HostExist
namespace GlobalTheory.EX.HostExist
theorem _root_.solution (hThin : ThinChoice) (hNP : NormPrimes) (hSP : SmallPrimeOne) (hTops : TopsChoice) (eps C5 : ℝ)
    (he : 0 < eps) (he' : eps < 1 / 52) (hC5 : 0 < C5) :
    ∃ CT2 C8 c6 Cb x0 : ℝ, 1 ≤ C8 ∧ 0 < c6 ∧ 0 < Cb ∧ ∀ (s : Scale) (R : Ranks) (q d : ℕ), s.eps = eps → x0 ≤ s.x → s.J ≤ 4 →
      RankVal s R → 2 ≤ R.e → R.toFrame = Formalism.HC.cyclicFrame R.e → Rowq s.x s.eps R.n q d → QDq s.x s.eps C5 q d →
      Boxq s.x s.eps q d →
      ∃ (H : Host R) (q0 : ℕ), H.q = q ∧ H.d = d ∧ H.QS = 4 * R.n ∧ H.CT2 = CT2 ∧ HostGood s C8 C5 c6 Cb H q0 ∧
        R.toFrame.Shares H.TT (s.x ^ (-1 + s.eps)) := by
  obtain ⟨c6, hc6, hThin⟩ := hThin eps he he'
  obtain ⟨xb, hThin⟩ := hThin 4
  obtain ⟨Cb, xc, hCb, hTops⟩ := hTops eps 4 he he'
  obtain ⟨C8, hC8, hAux⟩ := GlobalTheory.T.exists_primes_in_progression_bounded hSP
  obtain ⟨xd, hG⟩ := GlobalTheory.T.exists_two_large_norm_one_primes hNP eps he he'
  obtain ⟨CT2, hT⟩ := GlobalTheory.T.exists_noRel_finset_card_ge
  obtain ⟨xe, hT⟩ := hT eps 4 he he'
  obtain ⟨xf, hlog⟩ := log_le_rpow_eventually eps C5 he hC5
  obtain ⟨xg, hbig⟩ := qd_big eps he he'
  obtain ⟨xh, hlt⟩ := cond_pow_lt eps C8 he hC8
  refine ⟨CT2, max C8 4, c6, Cb, max (max xb (max xc xd)) (max (max xe xf) (max xg xh)), le_max_of_le_left hC8, hc6, hCb,
    fun s R q d hs hx hJ hR h2e hφ hrow hqd hbox => ?_⟩
  simp only [max_le_iff] at hx
  obtain ⟨⟨hb, hc, hd⟩, ⟨hxe, hf⟩, hg, hh⟩ := hx
  have hfr : ∀ (φ : Formalism.HC.Frame) (e : ℕ), φ = Formalism.HC.cyclicFrame e → Function.Injective φ.h ∧ φ.o = 1 ∧ φ.ord = 2 ^ e := by
    rintro _ e rfl
    exact ⟨Formalism.HC.frameCyc_h_injective e 1, Formalism.HC.cyclicFrame_index e, rfl⟩
  obtain ⟨hinj, ho1, hord⟩ := hfr _ _ hφ
  have ho4 : (R.o : ℝ) ≤ 4 := by rw [ho1]; norm_num
  have hn : 1 ≤ R.n := R.ord_pos
  have hq8 : q % 8 = 3 := hrow.2.1
  have hd16 : d % 16 = 7 := hrow.2.2.2.2.2.1
  have hyp : Formalism.FrobeniusOrbits.HostHyp q d :=
    ⟨hrow.1, hrow.2.2.2.2.1, hq8, hd16, by rw [← kronSym_of_odd _ (by omega)]; exact hrow.2.2.2.2.2.2.2.2.1⟩
  have hN : 30 ≤ 4 * R.n * q * d := by
    have : 4 * 1 * 3 * 7 ≤ 4 * R.n * q * d := by gcongr <;> omega
    omega
  have hd100 : 100 ≤ d := by
    have h1 := (hbig s R q d hs hg hR hrow).1.2
    have h2 := R.rank_add_five_le
    have h3 := R.m_add_three_le_k
    have h4 := R.two_le_m
    have hr : 6 ≤ R.r := by unfold Ranks.r; omega
    have ht : 11 ≤ R.t := by omega
    have h5 : 4 * 11 * 6 ≤ 4 * R.t * R.r := by gcongr
    omega
  have hmod := modRow_of_rowq (pairWin_self s) hn hd100 hrow
  obtain ⟨p, p', q0, hp, hp', hq0, hpp, hq0p, hq0p', mp, mp', mq0, lp, lp', lq0⟩ := hAux _ hN
  have hmono : ((4 * R.n * q * d : ℕ) : ℝ) ^ C8 ≤ ((4 * R.n * q * d : ℕ) : ℝ) ^ max C8 4 :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ 4 * R.n * q * d)) (le_max_left _ _)
  have kp := lp.trans hmono
  have kp' := lp'.trans hmono
  have kq0 := lq0.trans hmono
  push_cast at lp lp' lq0
  obtain ⟨g, hgi, hg01, hdisj⟩ := hG s R _ d hs hd hR hmod
  obtain ⟨T, t1, t2, t3, t4, t5, t6⟩ := hT s R hs hxe hR ho4
  have hlt' := hlt s R q d hs hh hrow
  have m15 : ∀ a : ℕ, a % (15 * (4 * R.n * q * d)) = 1 → a % 15 = 1 ∧ a % (4 * R.n * q * d) = 1 := fun a h =>
    mod_of_mod_lcm (by omega) (mod_lcm_of_mod_mul (by omega) h)
  have hodd : ∀ l ∈ ({g 0, g 1, p, p', q0} : Finset ℕ), l % 2 = 1 := by
    have o1 : ∀ a : ℕ, a % (4 * R.n * q * d) = 1 → a % 2 = 1 := fun a h => by
      rw [← Nat.mod_mod_of_dvd a (⟨2 * R.n * q * d, by ring⟩ : 2 ∣ 4 * R.n * q * d), h]
    have o2 : ∀ i, g i % 2 = 1 := fun i => by
      have h1 : p < g i := by exact_mod_cast (lp.trans_lt hlt').trans_le (hgi i).2.1
      have h2 := hp.two_le
      exact ((hgi i).1.eq_two_or_odd).resolve_left (by omega)
    intro l hl
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl | rfl | rfl
    exacts [o2 0, o2 1, o1 _ (m15 _ mp).2, o1 _ (m15 _ mp').2, o1 _ mq0]
  obtain ⟨H0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12⟩ := exists_host R q d ⌊s.x ^ (s.ez / 5)⌋₊ hyp
    (hbig s R q d hs hg hR hrow).1 (hbig s R q d hs hg hR hrow).2 h2e hinj
    (by rw [ho1, one_pow]; exact Nat.one_le_two_pow)
    (fun l hl h2 hle => by
      rw [← kronSym_of_odd _ (fun h => h2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hl).1 h).symm)]
      refine hrow.2.2.2.2.2.2.2.2.2.1 l hl (((Nat.le_floor_iff ?_).1 hle).trans
        ((pairWin_self s).rpow_ez_le (by norm_num)))
      have := s.one_lt_alt
      positivity)
    g p p' q0 (fun i => (hgi i).1) hg01 hp hp' hpp ⟨(m15 p mp).1, (m15 p' mp').1⟩
    (fun i => ⟨fun h => by have := (hgi i).2.1; rw [← h] at this; linarith,
      fun h => by have := (hgi i).2.1; rw [← h] at this; linarith⟩)
    hodd T (Lwv s) t6 t1 t2 CT2
  subst e1 e2 e4 e5 e6 e9 e11
  have hQS : H0.QS = 4 * R.n := by
    rw [e12, show R.n = 2 ^ R.e from hord]; ring
  have hQR : (H0.QS : ℝ) = 4 * R.n := by exact_mod_cast hQS
  rw [← hQS] at hN hgi m15 mp mp' mq0 kp kp' kq0
  push_cast at kp kp' kq0
  obtain ⟨TT, tt1, tt2, hbad, hsh⟩ := hTops s R H0 hs hc hR hJ ho4 e3.ge
  have hnorm := fun i => GlobalTheory.T.norm_one_prime_elements R H0 (H0.QS * H0.q * H0.d) (H0.g i) (by omega) (hgi i).2.2.2
  have hgm : ∀ i, H0.g i % (H0.QS * H0.q * H0.d) = 1 := fun i =>
    (hnorm i).2.trans (Nat.mod_eq_of_lt (by omega))
  have hsplit := GlobalTheory.HostSplit.split_of_one_mod R H0
  have hpr : PairRow s.x s.eps H0 := by
    rw [pairRow_iff_rowq, hQS, Nat.mul_div_cancel_left _ (by norm_num)]
    exact hrow
  have hbH : BoxH { H0 with TT := TT } s.x s.eps := UpperTheory.box_bound_for_host R _ _ _ hinj e12 hbox
  have hcond : Real.log ((H0.QS : ℝ) * H0.q * H0.d) ≤ 3 * s.x ^ (s.eps / 5) * Real.log s.x ^ 2 := by
    have := hmod.2.2.2.2.2
    rw [← hQS] at this
    push_cast at this
    exact this
  have h4 : (4 : ℝ) ≤ max C8 4 := le_max_right _ _
  refine ⟨{ H0 with TT := TT }, q0, rfl, rfl, hQS, rfl,
    ⟨⟨⟨s.x, pairWin_self s, hpr⟩, ⟨tt1, tt2⟩, t4, ⟨kp, kp'⟩, fun i => ⟨(hgi i).2.1, (hgi i).2.2.1⟩, e10, e8, e3.ge,
      hJ.trans h4, ho4.trans h4, hQR.trans_le (mul_le_mul_of_nonneg_right h4 (Nat.cast_nonneg _))⟩,
    ⟨fun i => ?_, hgm, ⟨?_, ?_⟩, fun l hl => ?_⟩, ?_, ?_, hqd, ⟨s.x, pairWin_self s, hpr, hbox, hbH⟩, ?_,
    hThin s R _ hs hb hR ho4 hQR.le hcond hbH.realBox, hbad, hdisj,
    fun i => (hnorm i).1, ⟨mod_lcm_of_mod_mul H0.condN_pos mp, mod_lcm_of_mod_mul H0.condN_pos mp'⟩,
    ⟨hq0, mq0, kq0, hq0p, hq0p'⟩, e7⟩, hsh⟩
  · obtain ⟨π, h1, h2, -⟩ := (hnorm i).1
    exact ⟨π, h1, h2⟩
  · exact (GlobalTheory.HostSplit.ncard_placesOver H0.E hp).symm.trans (hsplit _ hp (m15 _ mp).2).1
  · exact (GlobalTheory.HostSplit.ncard_placesOver H0.E hp').symm.trans (hsplit _ hp' (m15 _ mp').2).1
  · have hl' : l ∈ H0.levelPrimes := hl
    rw [e7] at hl'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl'
    rcases hl' with rfl | rfl | rfl | rfl | rfl
    · exact (hsplit _ (hgi 0).1 (hgm 0)).2
    · exact (hsplit _ (hgi 1).1 (hgm 1)).2
    · exact (hsplit _ hp (m15 _ mp).2).2
    · exact (hsplit _ hp' (m15 _ mp').2).2
    · exact (hsplit _ hq0 mq0).2
  · rw [← e10] at t3
    exact t3
  · rw [← e10] at t5
    exact t5
  · refine (abs_dlogH_le { H0 with TT := TT } hqd).trans ?_
    rw [hs]
    exact hlog s.x hf
end GlobalTheory.EX.HostExist
