-- Prove2me | solution 1 for Formalism.L2.SG.Pf.LocModel.clK_core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T07:29:39.252599+00:00
-- url     : https://prove2.me/submissions/f103c6c7-b98d-4bf4-ab06-659fecffdc84

import Mathlib
import Definitions.hex_b1.hex_2e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DataCut
import Definitions.hex_53.hex_b3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_SupportProposition
import Definitions.hex_e5.hex_46.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_DataInst
import Definitions.hex_f8.hex_27.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_LocalModelsSplitCofinite
import Definitions.hex_d2.hex_e1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ProductFormulaHaar_BasisEApply
import Definitions.hex_6f.hex_e8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ProductFormulaHaar_DenEqOneOfForallPadicNormLeOne
import Definitions.hex_d0.hex_4a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalOrbitGerms
import Definitions.hex_5f.hex_47.Def_Formalism_DoubleCosetMeasures_LatticeCoset
import Definitions.hex_69.hex_43.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocModel
import Theorems.hex_52.hex_c6.Thm_Formalism_L2_SG_Pf_LocModel_ptUnitAE_body
import Theorems.hex_7c.hex_ac.Thm_Formalism_L2_SG_Pf_LocModel_plF_nonempty
import Theorems.hex_37.hex_49.Thm_Formalism_L2_SG_Pf_LocModel_kp_ePt
import Theorems.hex_59.hex_67.Thm_Formalism_L2_SG_Pf_LocModel_locK_eq_kp
import Theorems.hex_fc.hex_c5.Thm_Formalism_L2_SG_Pf_LocModel_topTerm_eq_localTerm
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_5e.hex_97.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_succ_succ
import Theorems.hex_82.hex_d3.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_succ_zero
import Theorems.hex_7b.hex_30.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_zero_succ
import Theorems.hex_9c.hex_4e.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_zero_zero
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_bb.hex_9d.Thm_Formalism_L2_SG_DataCut_dfac_eq_one
import Theorems.hex_13.hex_d9.Thm_Formalism_L2_SG_DataCut_locK_eq_one
import Theorems.hex_73.hex_76.Thm_Formalism_L2_S_ptEquiv_apply
import Theorems.hex_ce.hex_5e.Thm_Formalism_MainNotions_LocalOrbitGerms_KKAll_proved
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
import Theorems.hex_7f.hex_a0.Thm_P2M_Formalism_GaloisIrreducibility_BorderedIndexCases_zero_ne_succ__49ef2f236cb8
import Theorems.hex_74.hex_4a.Thm_PI_GGMirBoundW_blkM_cc
import Theorems.hex_d6.hex_25.Thm_PI_GGMirBoundW_blkM_cl
import Theorems.hex_01.hex_76.Thm_PI_GGMirBoundW_blkM_lc
import Theorems.hex_85.hex_fd.Thm_PI_GGMirBoundW_blkM_ll
import Theorems.hex_58.hex_ec.Thm_PI_GGMirBoundW_colM_cc
import Theorems.hex_ce.hex_c8.Thm_PI_GGMirBoundW_colM_cl
import Theorems.hex_2e.hex_eb.Thm_PI_GGMirBoundW_colM_lc
import Theorems.hex_56.hex_4e.Thm_PI_GGMirBoundW_colM_ll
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
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.blk_revF
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.revF_revF
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.revF_val
attribute [local simp] Formalism.FourierDecayAlt.P.A5x5.mv_apply
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_succ_succ
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_succ_zero
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_zero_succ
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_zero_zero
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.Frame.iso_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.L2.S.ptEquiv_apply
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
attribute [local simp] P2M_Formalism_GaloisIrreducibility_BorderedIndexCases_zero_ne_succ__49ef2f236cb8
attribute [local simp] PI.GGMirBoundW.blkM_cc
attribute [local simp] PI.GGMirBoundW.blkM_cl
attribute [local simp] PI.GGMirBoundW.blkM_lc
attribute [local simp] PI.GGMirBoundW.blkM_ll
attribute [local simp] PI.GGMirBoundW.colM_cc
attribute [local simp] PI.GGMirBoundW.colM_cl
attribute [local simp] PI.GGMirBoundW.colM_lc
attribute [local simp] PI.GGMirBoundW.colM_ll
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
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.LocModel
open NumberField IsDedekindDomain ValuativeRel Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups Formalism.FourierDecayAlt Formalism.L2.SG.DataInst
open Classical
variable {D : Formalism.BasicNotions.D7}
namespace Formalism.L2.SG.Pf.LocModel
theorem _root_.solution {δ : ∀ p : PlF D, (D.s.atP p).Fp}
    {M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep} (hA : ∀ p, Agree δ M p) (T T' i : ℕ)
    (Y : Finset (TB.Pt D.host.E)) :
    ∃ (P : Type) (_ : Fintype P) (pl : P → PB.Place D.host.E) (η : ∀ p, TB.Pt D.host.E → A5.Point (pl p).K)
      (cl : P → TB.Pt D.host.E → Option D.host.E) (d : P → TB.Pt D.host.E → ℂ) (a : TB.Pt D.host.E → ℝ),
      ∀ x ∈ Y, ∀ y ∈ Y, KrOf δ M T T' i x y = (a x : ℂ) * a y *
        ∏ p, if cl p x = cl p y then
          d p x * (starRingEnd ℂ) (d p y) * A5.Kp (pl p).R (pl p).ψ (η p x) (η p y) else 0 := by
  have hOK : ∀ p, (M p).OK := fun p => (hA p).1
  obtain ⟨p0⟩ := plF_nonempty D
  have hk0 : A5.Kp (placeOf M hOK p0).R (placeOf M hOK p0).ψ (ePt (placeOf M hOK p0).K)
      (ePt (placeOf M hOK p0).K) = 1 := kp_ePt (M p0) (hOK p0)
  have hunit : ∀ z : ℂ, (∏ _q : Unit, if (none : Option D.host.E) = none then
      (1 : ℂ) * (starRingEnd ℂ) 1 * A5.Kp (placeOf M hOK p0).R (placeOf M hOK p0).ψ (ePt (placeOf M hOK p0).K)
        (ePt (placeOf M hOK p0).K) else 0) * z = z := by
    intro z
    rw [Fintype.prod_unique, if_pos rfl, hk0, map_one, one_mul, one_mul, one_mul]
  by_cases h0 : i = 0
  · subst h0
    refine ⟨Unit, inferInstance, fun _ => placeOf M hOK p0, fun _ _ => ePt _, fun _ _ => none, fun _ _ => 1,
      fun x => if x = [] then 1 else 0, ?_⟩
    intro x _ y _
    rw [mul_comm, hunit]
    unfold KrOf
    rw [if_pos rfl]
    by_cases hx : x = [] <;> by_cases hy : y = [] <;> simp [hx, hy]
  by_cases hbig : D.R.rS + 1 < i
  · refine ⟨Unit, inferInstance, fun _ => placeOf M hOK p0, fun _ _ => ePt _, fun _ _ => none, fun _ _ => 1,
      fun _ => 0, ?_⟩
    intro x _ y _
    rw [mul_comm, hunit]
    unfold KrOf
    rw [if_neg h0, if_pos hbig]
    simp
  have hle : i ≤ D.R.rS + 1 := by omega

  let bad : TB.Pt D.host.E → Finset (PlF D) := fun x =>
    match ptOfList i x with
    | none => ∅
    | some w => (LocModel.ptUnitAE_body D δ M hA T T' i w hle).toFinset
  set B : Finset (PlF D) := insert p0 (Y.biUnion bad) with hB
  have hp0 : p0 ∈ B := Finset.mem_insert_self _ _
  have hgood : ∀ x ∈ Y, ∀ w, ptOfList i x = some w → ∀ p, p ∉ B → p ∉ Formalism.L2.SG.DataCut.badSet δ M T T' i w := by
    intro x hx w hw p hp hbad
    apply hp
    refine Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨x, hx, ?_⟩)
    simp only [bad, hw]
    exact (Set.Finite.mem_toFinset _).2 hbad
  by_cases ht : i = D.R.rS + 1
  · subst ht
    refine ⟨{p // p ∈ B}, inferInstance, fun q => placeOf M hOK q.1,
      fun q x => etaL δ T T' (D.R.rS + 1) q.1 x, fun _ x => clT x, fun q x => dT M δ T T' q.1 x,
      aL (D.R.rS + 1), ?_⟩
    intro x hx y hy
    rcases hxw : ptOfList (D.R.rS + 1) x with _ | w
    · have h1 : KrOf δ M T T' (D.R.rS + 1) x y = 0 := by
        unfold KrOf; rw [if_neg (Nat.succ_ne_zero _), if_neg (lt_irrefl _), hxw]
      have h2 : aL (D.R.rS + 1) x = 0 := by unfold aL; rw [hxw]
      rw [h1, h2]; simp
    rcases hyw : ptOfList (D.R.rS + 1) y with _ | w'
    · have h1 : KrOf δ M T T' (D.R.rS + 1) x y = 0 := by
        unfold KrOf; rw [if_neg (Nat.succ_ne_zero _), if_neg (lt_irrefl _), hxw, hyw]
      have h2 : aL (D.R.rS + 1) y = 0 := by unfold aL; rw [hyw]
      rw [h1, h2]; simp
    have hK : KrOf δ M T T' (D.R.rS + 1) x y = KtopG M δ T T' w w' / ((phi (D.R.rS + 1) x : ℂ) * (phi (D.R.rS + 1) y : ℂ)) := by
      unfold KrOf
      rw [if_neg (Nat.succ_ne_zero _), if_neg (lt_irrefl _), hxw, hyw]
      simp only
      rw [Kglob, dif_pos rfl]
    rw [hK]
    have hcl : ∀ q : {p // p ∈ B}, (clT x = clT y) = (kind w = kind w') := by
      intro q; simp [clT, hxw, hyw]
    have hprod : (∏ q : {p // p ∈ B}, if clT x = clT y then
          dT M δ T T' q.1 x * (starRingEnd ℂ) (dT M δ T T' q.1 y) *
            A5.Kp (placeOf M hOK q.1).R (placeOf M hOK q.1).ψ (etaL δ T T' (D.R.rS + 1) q.1 x)
              (etaL δ T T' (D.R.rS + 1) q.1 y) else 0) = KtopG M δ T T' w w' := by
      have hc : (clT x = clT y) ↔ (kind w = kind w') := by simp [clT, hxw, hyw]
      unfold KtopG
      by_cases hk : kind w = kind w'
      · rw [if_pos hk]
        simp only [if_pos (hc.2 hk)]
        have e1 : ∀ q : {p // p ∈ B}, dT M δ T T' q.1 x * (starRingEnd ℂ) (dT M δ T T' q.1 y) *
            A5.Kp (placeOf M hOK q.1).R (placeOf M hOK q.1).ψ (etaL δ T T' (D.R.rS + 1) q.1 x)
              (etaL δ T T' (D.R.rS + 1) q.1 y) = KtopP M δ T T' q.1 w w' := fun q =>
          topTerm_eq_localTerm hA T T' q.1 hxw hyw
        rw [Fintype.prod_congr _ _ e1, Finset.prod_coe_sort B (fun p => KtopP M δ T T' p w w')]
        symm
        refine finprod_eq_prod_of_mulSupport_subset _ fun p hp => ?_
        by_contra hpB
        apply hp
        have g1 := hgood x hx w hxw p hpB
        have g2 := hgood y hy w' hyw p hpB
        have hs : (M p).split = none := by
          simp only [Formalism.L2.SG.DataCut.badSet, Set.mem_ofPred_eq, not_not] at g1; exact g1.1
        show KtopP M δ T T' p w w' = 1
        unfold KtopP
        rw [Formalism.L2.SG.DataCut.dfac_eq_one hA hs, Formalism.L2.SG.DataCut.dfac_eq_one hA hs,
          Formalism.L2.SG.DataCut.locK_eq_one Formalism.MainNotions.LocalOrbitGerms.KKAll_proved hA g1 g2]
        simp
      · rw [if_neg hk]
        refine Finset.prod_eq_zero (Finset.mem_univ ⟨p0, hp0⟩) ?_
        rw [if_neg (fun h => hk (hc.1 h))]
    rw [hprod]
    have hax : aL (D.R.rS + 1) x = (phi (D.R.rS + 1) x)⁻¹ := by unfold aL; rw [hxw]
    have hay : aL (D.R.rS + 1) y = (phi (D.R.rS + 1) y)⁻¹ := by unfold aL; rw [hyw]
    rw [hax, hay]
    rw [div_eq_mul_inv, mul_inv, Complex.ofReal_inv, Complex.ofReal_inv]
    ring
  · refine ⟨{p // p ∈ B}, inferInstance, fun q => placeOf M hOK q.1,
      fun q x => etaL δ T T' i q.1 x, fun _ _ => none, fun q x => dL δ T T' i q.1 x, aL i, ?_⟩
    intro x hx y hy
    rcases hxw : ptOfList i x with _ | w
    · have h1 : KrOf δ M T T' i x y = 0 := by
        unfold KrOf; rw [if_neg h0, if_neg hbig, hxw]
      have h2 : aL i x = 0 := by unfold aL; rw [hxw]
      rw [h1, h2]; simp
    rcases hyw : ptOfList i y with _ | w'
    · have h1 : KrOf δ M T T' i x y = 0 := by
        unfold KrOf; rw [if_neg h0, if_neg hbig, hxw, hyw]
      have h2 : aL i y = 0 := by unfold aL; rw [hyw]
      rw [h1, h2]; simp
    have hK : KrOf δ M T T' i x y = (∏ᶠ p, locK M δ T T' p i w w') / ((phi i x : ℂ) * (phi i y : ℂ)) := by
      unfold KrOf
      rw [if_neg h0, if_neg hbig, hxw, hyw]
      simp only
      rw [Kglob, dif_neg ht]
    rw [hK]
    have e1 : ∀ q : {p // p ∈ B}, (if (none : Option D.host.E) = none then
        dL δ T T' i q.1 x * (starRingEnd ℂ) (dL δ T T' i q.1 y) *
          A5.Kp (placeOf M hOK q.1).R (placeOf M hOK q.1).ψ (etaL δ T T' i q.1 x) (etaL δ T T' i q.1 y)
        else 0) = locK M δ T T' q.1 i w w' := fun q => by
      rw [if_pos rfl]
      exact locK_eq_kp hA T T' i q.1 hxw hyw
    rw [Fintype.prod_congr _ _ e1, Finset.prod_coe_sort B (fun p => locK M δ T T' p i w w')]
    have hf : ∏ᶠ p, locK M δ T T' p i w w' = ∏ p ∈ B, locK M δ T T' p i w w' := by
      refine finprod_eq_prod_of_mulSupport_subset _ fun p hp => ?_
      by_contra hpB
      exact hp (Formalism.L2.SG.DataCut.locK_eq_one Formalism.MainNotions.LocalOrbitGerms.KKAll_proved hA
        (hgood x hx w hxw p hpB) (hgood y hy w' hyw p hpB))
    rw [hf]
    have hax : aL i x = (phi i x)⁻¹ := by unfold aL; rw [hxw]
    have hay : aL i y = (phi i y)⁻¹ := by unfold aL; rw [hyw]
    rw [hax, hay]
    rw [div_eq_mul_inv, mul_inv, Complex.ofReal_inv, Complex.ofReal_inv]
    ring
end Formalism.L2.SG.Pf.LocModel
