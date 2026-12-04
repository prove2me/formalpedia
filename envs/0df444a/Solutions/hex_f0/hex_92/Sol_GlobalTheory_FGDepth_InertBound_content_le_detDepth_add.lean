-- Prove2me | solution 1 for GlobalTheory.FGDepth.InertBound.content_le_detDepth_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T10:15:34.110675+00:00
-- url     : https://prove2.me/submissions/8a45a6bf-d435-4c0f-80e9-5da294119862

import Mathlib
import Definitions.hex_4e.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_PeriodValuationTheory
import Definitions.hex_7b.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_WtSubOneLe
import Definitions.hex_7c.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_PtBasisMapGood
import Definitions.hex_53.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsSatFrame
import Definitions.hex_ba.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsExpEqOfSubstLg
import Definitions.hex_aa.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_TypicalBasisCoordinates
import Definitions.hex_cb.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ChainLemmaMultivariatePowerSeriesCoordinateForm
import Definitions.hex_71.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalGroupDeterminantPowDepthBasisChangeInvariaStatement
import Definitions.hex_80.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentialOperatorDepthIntegralCoordinatesStatement
import Definitions.hex_a0.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeFormalGroupDeterminantPowDepthOfRadiiStatement
import Definitions.hex_00.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTypicalCurveBasisAdaptedToSaturatedFrameStatement
import Definitions.hex_cd.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrdGeExpOfLogSumTwoRadiiStatement
import Definitions.hex_c4.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContentLeDetDepthAdd
import Theorems.hex_4a.hex_ff.Thm_GlobalTheory_FGDepth_InertBound_exists_chart_coords
import Theorems.hex_97.hex_8a.Thm_GlobalTheory_FGDepth_InertBound_lgSum_mulMatrix
import Theorems.hex_7c.hex_7e.Thm_GlobalTheory_FGDepth_InertBound_subst_sum_lgCurve
import Theorems.hex_3f.hex_f7.Thm_GlobalTheory_FGDepth_InertBound_sum_radii_le
import Theorems.hex_e9.hex_cf.Thm_Formalism_BasicNotions_Loc_GoodCoef_good
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_dd.hex_d6.Thm_GlobalTheory_BoundedPowerSeriesDisc_evalBounded_C
import Theorems.hex_2a.hex_94.Thm_GlobalTheory_BoundedPowerSeriesDisc_evalBounded_X
import Theorems.hex_97.hex_13.Thm_GlobalTheory_ChainCoord_ord_mono
import Theorems.hex_1a.hex_33.Thm_GlobalTheory_ChainCoord_ord_sum
import Theorems.hex_de.hex_f2.Thm_GlobalTheory_ChainCoord_ord_zero
import Theorems.hex_3e.hex_a0.Thm_GlobalTheory_FormalSeries_jacobian_X
import Theorems.hex_3d.hex_4e.Thm_GlobalTheory_FormalSeries_jacobian_apply
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_47.hex_ed.Thm_GlobalTheory_T_differentialOperatorDepth_integral_coordinates
import Theorems.hex_18.hex_03.Thm_GlobalTheory_T_exists_typicalCurve_basis_adapted_to_saturated_frame
import Theorems.hex_9c.hex_37.Thm_GlobalTheory_T_formalGroupDeterminantPowDepth_basis_change_invariant
import Theorems.hex_dc.hex_10.Thm_GlobalTheory_T_le_formalGroupDeterminantPowDepth_of_radii
import Theorems.hex_08.hex_f6.Thm_GlobalTheory_T_ordGe_exp_of_logSum_two_radii
import Theorems.hex_8f.hex_7e.Thm_GlobalTheory_TorusExt_qkMk_g
import Theorems.hex_c7.hex_2c.Thm_GlobalTheory_TorusExt_qkMk_y
import Theorems.hex_6c.hex_4f.Thm_GlobalTheory_basisMap_eq_ptBasisMap
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_25.hex_47.Thm_P2M_ReciprocityTheory_ChartRestriction_G_Sh_pt5v__3a778f04dc14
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
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm
import Theorems.hex_ca.hex_71.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_trans
import Theorems.hex_20.hex_13.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTb_tangent_eq_lc_zero
import Theorems.hex_d4.hex_6a.Thm_ReciprocityTheory_ChartRestriction_G_Sh_ptBasisMap_good
import Theorems.hex_b1.hex_ee.Thm_ReciprocityTheory_ChartRestriction_G_Sh_ptBasisMap_inv
import Theorems.hex_a7.hex_50.Thm_ReciprocityTheory_ChartRestriction_G_Sh_ptBasisMap_lg
import Theorems.hex_2c.hex_5d.Thm_ReciprocityTheory_ChartRestriction_G_Sh_pt_inv_int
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
attribute [local simp] GlobalTheory.BoundedPowerSeriesDisc.evalBounded_C
attribute [local simp] GlobalTheory.BoundedPowerSeriesDisc.evalBounded_X
attribute [local simp] GlobalTheory.FormalSeries.jacobian_X
attribute [local simp] GlobalTheory.FormalSeries.jacobian_apply
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.TorusExt.qkMk_g
attribute [local simp] GlobalTheory.TorusExt.qkMk_y
attribute [local simp] GlobalTheory.restrictPoints_val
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
open MvPowerSeries ReciprocityTheory.PGsh ReciprocityTheory.ChartRestriction.G.Sh GlobalTheory.FGDepth
open GlobalTheory GlobalTheory.FGDepth GlobalTheory.FGDepth.InertBound
open GlobalTheory.ChainCoord
namespace GlobalTheory.FGDepth.InertBound
theorem _root_.solution :
    ∀ (C : Type) [Field C] [IsAlgClosed C] [CharZero C] (v : AddValuation C (WithTop ℝ)) (p : ℕ),
      p.Prime → v (p : C) = 1 → ∀ (d h : ℕ), 0 < h → ∀ (ty : Fin d → ZMod h) (G : LogFGL v d),
        MuAction G p h ty → ∀ (τ : ZMod h) (j i c : ℕ),
          (Finset.univ.filter fun a => ty a = τ + 1).card ≤ j →
          ∀ u : Fin i → Fin d → C, IsSatFrame v u → (∀ a e, ty e ≠ τ → u a e = 0) →
            content v (detPow C i c) ≤ detDepth G u c +
              ((2 * i * c / ((p : ℝ) * (p - 1)) + 2 * j * c / ((p : ℝ) - 1) : ℝ) : EReal) := by
  intro C _ _ _ v p hp hv d h hh ty G μ τ j i c hcard u hu hsupp
  classical
  obtain ⟨γ, r, g, hB, -, hgdet, htan, hgood⟩ :=
    GlobalTheory.T.exists_typicalCurve_basis_adapted_to_saturated_frame C v p hp hv d h hh ty G μ τ j i hcard u hu hsupp
  obtain ⟨hγ, hγty, hdet⟩ := hB
  have e1 : detDepth G u c = detDepth G (fun a => tangent (γ (r a))) c := by
    rw [← GlobalTheory.T.formalGroupDeterminantPowDepth_basis_change_invariant C v i d c G u g hgdet]
    congr 1
    funext a
    exact (htan a).symm
  obtain ⟨Ψ, hΨi, hΨ0, hΨΦ, hΦΨ⟩ := ptBasisMap_inv G hγ hdet
  have hΦg := ptBasisMap_good G hγ
  set T : Matrix (Fin d) (Fin d) C := Matrix.of fun a b => tangent (γ a) b with hT
  obtain ⟨hTu, hTinv⟩ := pt_inv_int (M := T) (fun a b => (hγ a b).2 1) hdet
  set L : Fin d → MvPowerSeries (Fin i) C := fun e => ∑ a, tangent (γ (r a)) e • X a with hLdef
  have hL0 : ∀ e, constantCoeff (L e) = 0 := by intro e; simp [L]
  obtain ⟨t, ht0, htL⟩ :=
    exists_chart_coords G (ptBasisMap G γ) Ψ (fun a => (hΦg a).1) hΨ0 hΨΦ L hL0
  have hp2 : 2 ≤ p := hp.two_le
  have hlg : ∀ b, lgSum p (fun a n e => G.lc p (γ a) n e) t b = L b := by
    intro b
    rw [← htL b, ptBasisMap_lg G hγ b,
      subst_sum_lgCurve G hp2 γ (fun a => (hγty a).1) t ht0 b]
  set c' : Fin d → ℕ → Fin d → C := fun a n b => ∑ e, G.lc p (γ a) n e * T⁻¹ e b with hc'
  set z' : Fin d → MvPowerSeries (Fin i) C := fun b => ∑ e, T⁻¹ e b • L e with hz'
  have hlg' : ∀ b, lgSum p c' t b = z' b := by
    intro b
    rw [hc', lgSum_mulMatrix]
    simp only [hlg, hz']
  set good : Fin d → Prop := fun b => G.lc p (γ b) 1 = 0 with hgoodDef
  set rad : Fin d → ℝ := fun b => if good b then 2 / ((p : ℝ) * (p - 1)) else 2 / ((p : ℝ) - 1)
    with hrad
  set ρ : Fin i → ℝ := fun a => rad (r a) with hρ
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hrad0 : ∀ b, 0 ≤ rad b := by
    intro b
    simp only [hrad]
    split_ifs
    · exact div_nonneg zero_le_two (mul_nonneg (by linarith) (by linarith))
    · exact div_nonneg zero_le_two (by linarith)
  have hTT : T * T⁻¹ = 1 := Matrix.mul_nonsing_inv T hTu
  have hc0 : ∀ a, c' a 0 = Pi.single a 1 := by
    intro a
    funext b
    have hte : ∀ e, G.lc p (γ a) 0 e = T a e := fun e => by
      simp only [hT, Matrix.of_apply]
      exact (congrFun (ReciprocityTheory.ChartRestriction.G.Sh.PTb.tangent_eq_lc_zero G p (fun e => (hγ a e).1)) e).symm
    simp only [hc', hte]
    rw [← Matrix.mul_apply, hTT, Matrix.one_apply, Pi.single_apply]
    by_cases hab : b = a
    · simp [hab]
    · simp [hab, Ne.symm hab]
  have hcn : ∀ a (n : ℕ) b, ((-(n : ℝ) : ℝ) : WithTop ℝ) ≤ v (c' a n b) := by
    intro a n b
    refine v.map_le_sum fun e _ => ?_
    rw [v.map_mul]
    exact le_add_of_le_of_nonneg ((pt5v' C v p hp hv d h ty G γ ⟨hγ, hγty, hdet⟩ a).1 n e)
      (hTinv e b)
  have hcg : ∀ a, good a → ∀ (n : ℕ) b, 1 ≤ n →
      ((1 - (n : ℝ) : ℝ) : WithTop ℝ) ≤ v (c' a n b) := by
    intro a ha n b hn
    refine v.map_le_sum fun e _ => ?_
    rw [v.map_mul]
    exact le_add_of_le_of_nonneg
      ((pt5v' C v p hp hv d h ty G γ ⟨hγ, hγty, hdet⟩ a).2 ha n e hn) (hTinv e b)
  have hzeq : ∀ b, z' b = ∑ a, ((1 : Matrix (Fin d) (Fin d) C) (r a) b) • (X a : MvPowerSeries (Fin i) C) := by
    intro b
    rw [← hTT]
    simp only [hz', hLdef, Finset.smul_sum, smul_smul, Matrix.mul_apply, Finset.sum_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun e _ => ?_
    simp only [hT, Matrix.of_apply]
    ring_nf
  have hz : ∀ b, OrdGe v ρ (z' b) (rad b) := by
    intro b
    rw [hzeq b]
    refine ord_sum _ fun a _ => ?_
    rw [Matrix.one_apply]
    split_ifs with hab
    · rw [one_smul]
      intro α
      rw [coeff_X]
      split_ifs with hα
      · subst hα
        have hs : ∑ m, ρ m * ((Finsupp.single a 1 : Fin i →₀ ℕ) m : ℝ) = ρ a := by
          simp [Finsupp.single_apply]
        rw [hs, v.map_one, ← hab]
        show ((rad (r a) - rad (r a) : ℝ) : WithTop ℝ) ≤ 0
        simp
      · simp
    · rw [zero_smul]
      exact ord_zero _
  have hD := GlobalTheory.T.ordGe_exp_of_logSum_two_radii C v p hp hv d i good c' hc0 hcn hcg ρ z' t hz ht0 hlg'
  have htord : ∀ b, OrdGe v ρ (t b) 0 := fun b => ord_mono (hD b) (hrad0 b)
  have e2 := GlobalTheory.T.differentialOperatorDepth_integral_coordinates C v i d c G (fun a => tangent (γ (r a))) (basisMap G γ) Ψ
    (fun a => by
      rw [basisMap_eq_ptBasisMap]
      exact ⟨(hΦg a).2, (hΦg a).1, hΨi a, hΨ0 a⟩)
    (fun a => by rw [basisMap_eq_ptBasisMap]; exact ⟨hΨΦ a, hΦΨ a⟩) t ht0
    (fun e => by rw [basisMap_eq_ptBasisMap]; exact htL e)
  rw [e1]
  have hS : (c : ℝ) * ∑ a, ρ a ≤ 2 * i * c / ((p : ℝ) * (p - 1)) + 2 * j * c / ((p : ℝ) - 1) := by
    have := sum_radii_le (d := d) p hp2 r good hgood
    have hc : (0 : ℝ) ≤ c := Nat.cast_nonneg c
    calc (c : ℝ) * ∑ a, ρ a ≤ c * (i * (2 / ((p : ℝ) * (p - 1))) + j * (2 / ((p : ℝ) - 1))) :=
          mul_le_mul_of_nonneg_left this hc
      _ = _ := by ring
  have hlowAll : ∀ B : ℝ, (∀ α ∈ (detPow C i c).support, ((B + (c : ℝ) * ∑ a, ρ a : ℝ) : WithTop ℝ) ≤
      v ((detPow C i c).coeff α * mfact α)) →
      (B : EReal) ≤ detDepth G (fun a => tangent (γ (r a))) c := by
    intro B hB
    rw [e2]
    refine le_iInf fun f => ?_
    have := GlobalTheory.T.le_formalGroupDeterminantPowDepth_of_radii C v i d c ρ t B ht0 htord hB f.1 f.2
    exact WithBot.coe_le_coe.2 this
  by_cases hfin : ∃ α ∈ (detPow C i c).support, v ((detPow C i c).coeff α * mfact α) ≠ ⊤
  · obtain ⟨α1, hα1, hne⟩ := hfin
    obtain ⟨α0, hα0, hmin⟩ := (detPow C i c).support.exists_min_image
      (fun α => v ((detPow C i c).coeff α * mfact α)) ⟨α1, hα1⟩
    have hne0 : v ((detPow C i c).coeff α0 * mfact α0) ≠ ⊤ := ne_top_of_le_ne_top hne (hmin α1 hα1)
    obtain ⟨κ, hκ⟩ := WithTop.ne_top_iff_exists.1 hne0
    have hlow := hlowAll (κ - (c : ℝ) * ∑ a, ρ a) (fun α hα => by
      rw [sub_add_cancel, hκ]; exact hmin α hα)
    have hcont : content v (detPow C i c) ≤ (κ : EReal) := by
      unfold content
      refine (iInf₂_le α0 hα0).trans (le_of_eq ?_)
      rw [← hκ]
      rfl
    refine hcont.trans ?_
    have e3 : (κ : EReal) = ((κ - (c : ℝ) * ∑ a, ρ a : ℝ) : EReal) + (((c : ℝ) * ∑ a, ρ a : ℝ) : EReal) := by
      rw [← EReal.coe_add]; congr 1; ring
    rw [e3]
    exact add_le_add hlow (EReal.coe_le_coe_iff.2 hS)
  · push_neg at hfin
    have htop : detDepth G (fun a => tangent (γ (r a))) c = ⊤ := by
      refine (EReal.eq_top_iff_forall_lt _).2 fun y => ?_
      refine lt_of_lt_of_le (EReal.coe_lt_coe_iff.2 (lt_add_one y)) (hlowAll (y + 1) fun α hα => ?_)
      rw [hfin α hα]
      exact le_top
    rw [htop, EReal.top_add_coe]
    exact le_top
end GlobalTheory.FGDepth.InertBound
