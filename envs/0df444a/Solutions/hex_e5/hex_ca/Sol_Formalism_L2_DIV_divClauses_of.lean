-- Prove2me | solution 1 for Formalism.L2.DIV.divClauses_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T11:43:09.934904+00:00
-- url     : https://prove2.me/submissions/8a044857-48d5-4eca-b84a-c1d48eceb60d

import Mathlib
import Definitions.hex_bc.hex_82.Def_Formalism_LocalToGlobal_Divisibility_Inputs
import Definitions.hex_cc.hex_61.Def_Formalism_LocalToGlobal_Divisibility_LiftLatLemmas
import Definitions.hex_e5.hex_42.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefUse
import Definitions.hex_00.hex_f5.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefExample
import Definitions.hex_b3.hex_1c.Def_Formalism_LocalToGlobal_IndefiniteForms_QuadraticExampleRankThreePackage
import Definitions.hex_ba.hex_ac.Def_Formalism_QuotientMetricDivisors_ReductionLemmaZero
import Definitions.hex_fd.hex_0b.Def_Formalism_QuotientMetricDivisors_FinalW
import Definitions.hex_c7.hex_57.Def_Formalism_QuotientMetricDivisors_SixthReductionExplicit
import Definitions.hex_29.hex_6e.Def_Formalism_MirabolicMackeyTheory_MirabolicIsMackey
import Definitions.hex_72.hex_d7.Def_Formalism_DivisorInequality_BaseLevelBoundsWithCovolume
import Definitions.hex_9c.hex_95.Def_Formalism_DivisorInequality_DivisorInequalityProofs_EvenDegreeWeightBounds
import Definitions.hex_92.hex_13.Def_Formalism_BranchSandwichDivisors_ChainDenominatorCoupled
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_f3.hex_2b.Def_Formalism_LocalToGlobal_Columns_ToHLat
import Definitions.hex_af.hex_8b.Def_Formalism_ThetaSupremumBounds_GaussianShiftBounds_PerEmbeddingCoupledBound
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_e5.hex_52.Def_Formalism_LocalToGlobal_Divisibility_DivisionHeightBoundStatement
import Theorems.hex_3e.hex_5f.Thm_Formalism_L2_DIV_HtNums_le_hu
import Theorems.hex_4a.hex_57.Thm_Formalism_L2_DIV_RecNums_divIneq
import Theorems.hex_a4.hex_f3.Thm_Formalism_L2_DIV_nK_of_cb
import Theorems.hex_1b.hex_8b.Thm_Formalism_L2_DIV_exists_cu
import Theorems.hex_99.hex_ae.Thm_Formalism_L2_DIV_nonempty_Ix
import Theorems.hex_7b.hex_30.Thm_Formalism_L2_DIV_height_chain_at
import Theorems.hex_19.hex_69.Thm_Formalism_DivisionValues_OperatorNormFrames_opNormAt_nonneg
import Theorems.hex_0b.hex_20.Thm_Formalism_DivisionValues_divIntoDualShift
import Theorems.hex_2f.hex_fd.Thm_Formalism_DivisionValues_latticeGlue
import Theorems.hex_a3.hex_a6.Thm_Formalism_DivisionValues_reduction_lemma_zero
import Theorems.hex_fa.hex_73.Thm_Formalism_DivisionValues_shiftEx
import Theorems.hex_c9.hex_f7.Thm_Formalism_DivisionValues_shiftMu
import Theorems.hex_80.hex_82.Thm_Formalism_DivisionValues_specDet
import Theorems.hex_70.hex_ed.Thm_Formalism_DivisorInequality_boundsMu
import Theorems.hex_60.hex_f7.Thm_Formalism_EigenvalueLevelCeiling_ramBasic
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_2b.hex_58.Thm_Formalism_L2_Col_Sizes_a_pos
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_f3.hex_53.Thm_Formalism_L2_Indef_IndefCols_intoDual
import Theorems.hex_4b.hex_14.Thm_Formalism_L2_Indef_IndefSide_boundsMu
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_6a.hex_a5.Thm_P2M_Formalism_L2_Indef_Examples__four_wf0_f09ec81eba5b
import Theorems.hex_e0.hex_aa.Thm_P2M_Formalism_L2_Indef_Examples__four_wf1_910da18cdf10
import Theorems.hex_12.hex_4b.Thm_P2M_Formalism_L2_Indef_Examples__three_wf0_e39c78b3882a
import Theorems.hex_8d.hex_9e.Thm_P2M_Formalism_L2_Indef_Examples__three_wf1_0926f3d3ec2d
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
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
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
open Module NumberField IsDedekindDomain
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.DivisionValues Formalism.EigenvalueLevelCeiling Formalism.L2.Indef
open Formalism.LatticeIndexTer (ph)
variable {K : Type} [Field K] [NumberField K] [StarRing K]
  {Bs : DefBase K} {Df0 Df1 : DefSide Bs} {Dc : DefCols Df1} {Sp : SPer Dc} {N : IndefNum Bs}
namespace Formalism.L2.DIV
theorem _root_.solution [IsTotallyComplex K] {Pl : Type} [Fintype Pl] [DecidableEq Pl] (wf0 : Df0.WF) (wf1 : Df1.WF)
    (P : IndefCore Df0 Df1 Dc Sp N) (R : RecNums Bs.J Pl) (u : Dc.Mem) (Nu : Submodule (𝓞 K) (Fin (Dc.a u) → K))
    (sg : HeightOneSpectrum (𝓞 K) → ℝ) (I : DivInputs P R u Nu sg) : DivClauses P R u Nu sg := by
  have : Nonempty Bs.Ix := nonempty_Ix wf0 P.base.pos
  have hsh := shiftEx K (Dc.a u) Nu I.Nu_lat (shiftZ sg) I.sg_fin
  refine ⟨?_, ?_, ?_, ?_⟩
  ·
    exact P.cols.intoDual divIntoDualShift latticeGlue wf1 u Nu (shiftLat Nu sg) sg (shiftZ sg) I.val2
      (fun w => Int.floor_le_ceil _) hsh.1
  ·
    have hX := fun v => OperatorNormFrames.opNormAt_nonneg (Pi.basisFun K (Fin (Dc.a u))) (Dc.Xc u) (Pi.basisFun K (Fin P.cols.D)).dualBasis
      (Formalism.HN.dualFrame P.cols.XE) v (P.cols.col.B u)
    by_cases hne : P.cols.col.B u = 0
    · refine exists_cu _ (fun _ => R.hu - meanLog P.cols.κ) _ hX (fun v => Or.inl ?_) (le_of_eq ?_)
      · rw [hne]; simp [Formalism.HN.opNormAt]
      · have hn : (0 : ℝ) < (Fintype.card (InfinitePlace K) : ℝ) := by
          have : 0 < Fintype.card (InfinitePlace K) := Fintype.card_pos
          exact_mod_cast this
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        field_simp
    · have nK := nK_of_cb I.cb (fun j v => ∑ l ∈ Finset.univ.filter (fun l => I.ch.lf l = j), I.hn.sz l v) I.nKcb
      obtain ⟨Hv, Hm⟩ := height_chain_at wf1 P.cols u hne I.X0 I.base_matrix_det_unit I.ch I.hn.hPn I.hn.sz I.nP nK
      have h1 := I.hn.le_hu (∑ j, N.l6 j) I.eig6
      refine exists_cu _ (fun v => I.hn.hPn + ∑ j, ∑ l ∈ Finset.univ.filter (fun l => I.ch.lf l = j), I.hn.sz l v -
        Real.log (P.cols.κ v) - minOver (fun p => ∑ j, Real.log (P.cols.lam j Bs.μ0 p v))) _ hX (fun v => Or.inr (Hv v)) ?_
      linarith [Hm, h1]
  ·
    have hB := P.base.boundsMu Formalism.DivisorInequality.boundsMu specDet reduction_lemma_zero latticeGlue ramBasic wf0 P.extra.untw I.eb I.heb
      I.Sy I.Sy_tw I.G0 I.LG I.E3 I.E2 I.gy I.ηy I.bi I.bLG I.biv I.borderedMinorImage I.twisted_third_sum_le
    have de0 : 0 ≤ N.de := I.de0
    have deQ : 3 * N.de * I.Q ≤ 1 := I.deQ
    have de3 : N.de ≤ 1 / 3 := by nlinarith [I.Q1]
    have hp := (P.extra.passage de0 de3 _ P.extra.fun0).2
    have hκ : P.cols.κ = P.base.κ := P.extra.level.2.1.symm
    set mu0 : ℝ := P.base.muCC - meanLog P.base.κ with hmu0def
    have hmu0 : mu0 ≤ boundB P I.LG I.E3 I.E2 := by
      have : P.base.muCC ≤ meanLog P.base.κ + (∑ j, N.l3 j) +
          2 * (∑ j, ∑ y ∈ P.base.Tw, lw y * ((ramw y : ℝ) * N.F0 y j)) + I.LG +
          (∑ j, (N.E1 j + I.E2 j)) + I.E3 := hB
      simp only [boundB, FoOf, hmu0def]
      linarith
    have hpass : 3 * N.de * (mu0 + N.hh + 28 * N.la) + 28 * N.la ≤ 1 + R.C0 * (R.m * R.lam0) := by
      have h1 : 3 * N.de * (mu0 + N.hh + 28 * N.la) ≤ 3 * N.de * I.Q :=
        mul_le_mul_of_nonneg_left (by linarith [I.Qb]) (by linarith)
      have h2 : 28 * R.lam0 ≤ R.C0 * (R.m * R.lam0) := by
        have h3 : R.lam0 ≤ R.m * R.lam0 := by nlinarith [R.p14, R.p35]
        nlinarith [I.constant_ge_twenty_eight, R.p35, R.c1]
      linarith [I.la_le]
    have hC : P.cols.muCC - meanLog P.cols.κ ≤ mu0 + (3 * N.de * (mu0 + N.hh + 28 * N.la) + 28 * N.la) := by
      rw [hκ, hmu0def]
      have : P.cols.muCC ≤ P.base.muCC + 3 * N.de * (P.base.muCC + (N.hh - meanLog P.base.κ) + 28 * N.la) +
          28 * N.la := hp
      have e : P.base.muCC + (N.hh - meanLog P.base.κ) + 28 * N.la =
          P.base.muCC - meanLog P.base.κ + N.hh + 28 * N.la := by ring
      rw [e] at this
      linarith
    have hM : mu0 ≤ (∑ j, ∑ ρ, R.pq j * R.w j ρ * R.logOm) + 2 * FoOf P +
        (I.El3 + I.LG + (∑ j, (N.E1 j + I.E2 j)) + I.E3) := by
      have h1 := I.L3main
      have h2 : boundB P I.LG I.E3 I.E2 = (∑ j, N.l3 j) + 2 * FoOf P + I.LG + (∑ j, (N.E1 j + I.E2 j)) + I.E3 := rfl
      linarith
    exact R.divIneq _ mu0 (FoOf P) _ _ hC hM hpass I.errB
  ·
    exact ((shiftMu K (Dc.a u) (Dc.Xc u) I.Xc_unit Nu (shiftLat Nu sg) I.Nu_lat hsh.2.1 (shiftZ sg) hsh.1).2 I.a_pos).2
end Formalism.L2.DIV
