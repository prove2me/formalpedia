-- Prove2me | solution 1 for GlobalTheory.Shares.inBasis_iff_vals
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:15:33.147873+00:00
-- url     : https://prove2.me/submissions/93ee96bd-635c-47d2-bfbc-8c9d9bc65b23

import Mathlib
import Definitions.hex_8d.hex_da.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_Generic
import Definitions.hex_17.hex_ec.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_TheoremZeroOfReducedInputs
import Definitions.hex_a2.hex_10.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_CombBound4Of
import Definitions.hex_3c.hex_ae.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_DescentStatementPf
import Definitions.hex_6a.hex_04.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_GenericSectionsPolynomialDictionaryStatement
import Definitions.hex_5a.hex_18.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_IndepSpanRankTransferLargeFieldComplexStatement
import Definitions.hex_0b.hex_df.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_InBasisIffPointValuesLinearIndependentSpan
import Theorems.hex_2e.hex_01.Thm_GlobalTheory_Shares_BasisVals_SameLin_symm
import Theorems.hex_2a.hex_11.Thm_GlobalTheory_Shares_BasisVals_indep_transfer
import Theorems.hex_1c.hex_97.Thm_GlobalTheory_Shares_BasisVals_mem_transfer
import Theorems.hex_26.hex_63.Thm_GlobalTheory_Shares_BasisVals_indep_iff
import Theorems.hex_08.hex_ab.Thm_GlobalTheory_Shares_BasisVals_class_mem_iff
import Theorems.hex_34.hex_40.Thm_GlobalTheory_Shares_BasisVals_span_top_iff
import Theorems.hex_de.hex_56.Thm_GlobalTheory_Shares_BasisVals_deep_vanish
import Theorems.hex_2b.hex_f9.Thm_GlobalTheory_Shares_BasisVals_s_pow_mul_mem
import Theorems.hex_10.hex_9e.Thm_GlobalTheory_Shares_BasisVals_sum_mem_sp
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_b0.hex_fd.Thm_GlobalTheory_T_genericSections_polynomial_dictionary
import Theorems.hex_52.hex_3d.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_DescPf_indep_iff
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
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.Gaps.EtaleWeightGaps GlobalTheory.Shares
open GlobalTheory GlobalTheory.Shares
open BasisVals
namespace GlobalTheory.Shares
theorem _root_.solution : ∀ (D : D7) (B : WeightFamilies.Prov D) (P : ModuliIntegralCharts.Prov D) (j : ℕ) (X : PJ D B P j) (ka wL wF : WeightFamilies.Wt D j) (G : GlobalFamilyData X ka wL wF) (R : Rdg X) (t : Idx D j G.N → ℂ) (T : ℕ) (Mg : Submodule B.KO (B.Cusp j ka)) (δ : ℕ) (xs : Fin δ → R.Y), R.Generic t → AnFacts R G.w t ka wF T Mg xs → addL wF wL T = ka → ∀ la, InBasis G la ↔ (LinearIndependent ℂ (vals xs fun i => R.ev (X.inc wF (G.th' i))) ∧ G.del = δ) := by
  intro D B P j X ka wL wF G R t T Mg δ xs hg hA _ la
  obtain ⟨-, -, h3, -⟩ := GlobalTheory.T.genericSections_polynomial_dictionary D B P j X R la G.N wL G.w t
  have hI : LinearIndependent (Kp X la G.N) (tL G la) ↔
      LinearIndependent ℂ (vals xs fun i => R.ev (X.inc wF (G.th' i))) := by
    refine (indep_iff X la G.w wF G.th').trans ?_
    simp only [indep_transfer X R la G.w t hg wF G.th']
    rw [Fintype.linearIndependent_iff]
    constructor
    · intro h c hc
      obtain ⟨m, hm⟩ := hA.vandiv 0 (∑ i, c i • R.ev (X.inc wF (G.th' i)))
        (by rw [addL_zero]; exact sum_mem_sp X R wF G.th' c)
        (fun q => by simpa [vals, Finset.sum_apply] using congrFun hc q)
      rw [zero_add] at hm
      exact h m c hm
    · intro h m c hc
      apply h c
      funext q
      have := deep_vanish X R G.w t _ (hA.zero q).2 hc
      rw [Pi.mul_apply, Pi.pow_apply, mul_eq_zero] at this
      have := this.resolve_left (pow_ne_zero _ (hA.zero q).1)
      simpa [vals, Finset.sum_apply] using this
  have hS : Submodule.span (Kp X la G.N) (Set.range (tL G la)) = ⊤ ↔
      Submodule.span ℂ (Set.range (vals xs fun i => R.ev (X.inc wF (G.th' i)))) = ⊤ := by
    constructor
    · intro h
      rw [eq_top_iff]
      rintro v -
      obtain ⟨f, hf, hv⟩ := hA.interp v
      obtain rfl : v = fun q => f (xs q) := funext fun q => (hv q).symm
      clear hv
      induction hf using Submodule.span_induction with
      | mem f hf =>
        obtain ⟨F, -, rfl⟩ := hf
        have hF : emb X la G.N (X.inc wF F) ∈ Vw X la G.N (addL wF wL 0) := by
          rw [addL_zero]; exact emb_mem_Vw X la G.N wF F
        have htop : Submodule.span (Kp X la G.N) (Set.range fun i => rho0 X la G.w wF
          ⟨emb X la G.N (X.inc wF (G.th' i)), emb_mem_Vw X la G.N wF _⟩) = ⊤ := h
        obtain ⟨m, hm⟩ := (class_mem_iff X la G.w wF G.th' 0 ⟨_, hF⟩).1 (htop ▸ Submodule.mem_top)
        obtain ⟨c, hc⟩ := (mem_transfer X R la G.w t hg wF G.th' 0 m (X.inc wF F)
          (by rw [addL_zero]; exact h3 _ _)).1 hm
        refine (Submodule.mem_span_range_iff_exists_fun ℂ).2 ⟨c, ?_⟩
        funext q
        have := deep_vanish X R G.w t _ (hA.zero q).2 hc
        rw [Pi.mul_apply, Pi.pow_apply, mul_eq_zero] at this
        have := this.resolve_left (pow_ne_zero _ (hA.zero q).1)
        rw [pow_zero, one_mul, Pi.sub_apply, sub_eq_zero] at this
        simpa [vals, Finset.sum_apply] using this.symm
      | zero => exact Submodule.zero_mem _
      | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
      | smul a x _ hx => exact Submodule.smul_mem _ a hx
    · intro h
      refine (span_top_iff X la G.w wF G.th').2 fun k F => ?_
      obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1
        (h ▸ Submodule.mem_top : (fun q => R.ev (X.inc _ F) (xs q) / R.s G.w t 0 (xs q) ^ k) ∈
          Submodule.span ℂ (Set.range (vals xs fun i => R.ev (X.inc wF (G.th' i)))))
      obtain ⟨m, hm⟩ := hA.vandiv k (R.ev (X.inc _ F) - R.s G.w t 0 ^ k * ∑ i, c i • R.ev (X.inc wF (G.th' i)))
        (Submodule.sub_mem _ (Submodule.subset_span ⟨F, trivial, rfl⟩)
          (s_pow_mul_mem X R la G.w t wF k (sum_mem_sp X R wF G.th' c)))
        (fun q => by
          have h1 : (∑ i, c i • R.ev (X.inc wF (G.th' i))) (xs q) =
              R.ev (X.inc _ F) (xs q) / R.s G.w t 0 (xs q) ^ k := by
            simpa [vals, Finset.sum_apply] using congrFun hc q
          rw [Pi.sub_apply, Pi.mul_apply, Pi.pow_apply, h1, mul_div_cancel₀ _ (pow_ne_zero _ (hA.zero q).1), sub_self])
      exact ⟨m, (mem_transfer X R la G.w t hg wF G.th' k m (X.inc _ F) (h3 _ _)).2 ⟨c, hm⟩⟩
  rw [InBasis, hI, hS]
  refine and_congr_right fun hli => ?_
  constructor
  · intro h
    have := finrank_span_eq_card hli
    rw [h] at this
    simpa using this.symm
  · intro h
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_eq_card hli]
    simpa using h
end GlobalTheory.Shares
