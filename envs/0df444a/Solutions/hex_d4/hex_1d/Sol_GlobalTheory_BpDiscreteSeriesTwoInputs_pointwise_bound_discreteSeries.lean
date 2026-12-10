-- Prove2me | solution 1 for GlobalTheory.BpDiscreteSeriesTwoInputs.pointwise_bound_discreteSeries
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-10T12:49:13.953204+00:00
-- url     : https://prove2.me/submissions/45e934bb-12b5-4873-8d76-41ced7b96353

import Mathlib
import Definitions.hex_03.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Jets_SupWOfSup
import Definitions.hex_00.hex_d8.Def_Development_AbelianVarietyTheory_Statements_DiscreteSeriesShifts_ThmBpDS
import Definitions.hex_d9.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_BesselIntegrals_BesselXiIntegrable
import Definitions.hex_e5.hex_cb.Def_Formalism_HermitianCurvature_HerGenC
import Definitions.hex_04.hex_44.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RegularityAtPlaceOfSubadditive
import Definitions.hex_e9.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_NumericalFamilyShapeGaps
import Definitions.hex_3f.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_DiscreteSeriesKFiniteCoeffCapelliEigenDecayStatement
import Definitions.hex_67.hex_61.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_PointwiseBoundCapelliEigenfunctionStatement
import Definitions.hex_1a.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_DiscreteSeriesCoefficientExpansionBoundBallStatement
import Definitions.hex_6c.hex_db.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_HcParamSubIntegral
import Definitions.hex_ca.hex_08.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_InterlaceHalf
import Definitions.hex_89.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MarginArithClosing
import Definitions.hex_e7.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_NumOfStdHyp
import Definitions.hex_20.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CapelliParamMemIntAddHalf
import Definitions.hex_a8.hex_75.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_PointwiseBoundDiscreteSeriesCoefficients
import Theorems.hex_cb.hex_3f.Thm_GlobalTheory_BpDiscreteSeriesTwoInputs_thmBpAt_mono
import Theorems.hex_6e.hex_b8.Thm_CompanionTheory_LimBd_URep_UnitaryRep_IsEquivalent_trans
import Theorems.hex_69.hex_e1.Thm_Formalism_FourierDecayAlt_P_A6x9_hb1
import Theorems.hex_03.hex_49.Thm_Formalism_FourierDecayAlt_P_A6x9_hb2
import Theorems.hex_0b.hex_e4.Thm_Formalism_FourierDecayAlt_P_DiscFubiniVolume_hp1
import Theorems.hex_20.hex_60.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hk
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_9f.hex_ec.Thm_Formalism_FourierDecayAlt_P_regularity_at_place
import Theorems.hex_0b.hex_f6.Thm_Formalism_FourierDecayAlt_Q_QRR_lam
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_07.hex_6c.Thm_GlobalTheory_BpStdNum_num_of_stdHyp
import Theorems.hex_82.hex_09.Thm_GlobalTheory_NumFam_num_fam
import Theorems.hex_2e.hex_90.Thm_GlobalTheory_StdGrid_std_grid
import Theorems.hex_41.hex_d5.Thm_GlobalTheory_T_discreteSeries_KFinite_coeff_capelli_eigen_decay
import Theorems.hex_42.hex_61.Thm_GlobalTheory_T_pointwiseBound_capelli_eigenfunction
import Theorems.hex_a6.hex_dd.Thm_GlobalTheory_capelliParam_mem_int_add_half
import Theorems.hex_b8.hex_ed.Thm_GlobalTheory_hcParam_sub_integral
import Theorems.hex_3b.hex_05.Thm_GlobalTheory_margin_arith_closing
import Theorems.hex_09.hex_9f.Thm_P2M_GlobalTheory_T_discreteSeries_coefficient_expansion_bound_ball__27913f82d2bf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BpJoin Formalism.FourierDecayAlt
open GlobalTheory GlobalTheory.BpDiscreteSeriesTwoInputs
namespace GlobalTheory.BpDiscreteSeriesTwoInputs
theorem _root_.solution : GlobalTheory.HCXi.BesselXiIntegrable → P5.ThmPActualCpt → ThmBpDS := by
  intro hXi hP Ch C₀ hC₀
  have hC : 0 ≤ 2 * |Ch| := by positivity
  obtain ⟨C₄, Cc, heig⟩ := GlobalTheory.T.pointwiseBound_capelli_eigenfunction hXi hP (2 * |Ch|) (2 * |Ch| / 2 + 6) C₀ hC (by positivity) hC₀
  obtain ⟨G₁, hnum⟩ := GlobalTheory.BpStdNum.num_of_stdHyp (C₀ + 10) (by positivity)
  obtain ⟨G₂, hgrid⟩ := GlobalTheory.StdGrid.std_grid
  obtain ⟨G₃, -, hmar⟩ := GlobalTheory.margin_arith_closing Cc C₀ hC₀
  refine ⟨max C₄ 0, max G₁ (max G₂ G₃), le_max_right _ _, ?_⟩
  intro Cg hCg P Wp Wq _ _ _ _ _ _ p lam lam' ka b n₀ p₀ R f hstd hgaps hDS hf hn1 hn2 hp1 hp2
  have hG₁ : G₁ ≤ Cg := (le_max_left _ _).trans hCg
  have hG₂ : G₂ ≤ Cg := ((le_max_left _ _).trans (le_max_right _ _)).trans hCg
  have hG₃ : G₃ ≤ Cg := ((le_max_right _ _).trans (le_max_right _ _)).trans hCg
  have hk : 2 ≤ P.k := p.hl.2.2
  obtain ⟨hOK, hz, hz', hT, hT', hty, hty'⟩ := p.hP
  have hka : 0 < ka := hstd.2.2.2.1
  have hkp : 0 < (1 / ka) ^ (2 * P.r) := by positivity
  have hT0 : 0 < P.T := (mul_pos_iff_of_pos_right hkp).1 (lt_of_lt_of_le one_pos hstd.2.2.2.2.2.2.1)
  have hT0' : 0 < P.T' := (mul_pos_iff_of_pos_right hkp).1 (lt_of_lt_of_le one_pos hstd.2.2.2.2.2.2.2.1)
  have hint : ∀ i ∈ Finset.Icc 1 P.k, (∃ a : ℤ, P.u i = (a : ℝ) + ((P.k : ℝ) - 1) / 2) ∧
      ∃ a : ℤ, P.u' i = (a : ℝ) + ((P.k : ℝ) - 1) / 2 := fun i hi =>
    ⟨GlobalTheory.capelliParam_mem_int_add_half P.k P.r Wp _ _ P.u hz (hT ▸ hT0) hty i hi,
      GlobalTheory.capelliParam_mem_int_add_half P.k P.r Wq _ _ P.u' hz' (hT' ▸ hT0') hty' i hi⟩
  obtain ⟨ν₀, hν, hn, habs⟩ := GlobalTheory.hcParam_sub_integral _ lam lam' hstd.1 hDS.1
  set d := Formalism.MainNotions.S.ThB.l1 lam' lam with hd
  have hd0 : 0 ≤ d := by rw [← hn]; positivity
  obtain ⟨hSN, hTb, hTb', hcases⟩ := hgrid Ch Cg hG₂ P lam ka b (200 * d) hk hstd hint hgaps
  have hn₀ : n₀ ≤ 30 * (P.r + 1) ^ 2 + 6 := by
    by_cases h : ∀ i ∈ Finset.Icc 1 P.k, P.u i = P.u' i
    · exact (hn1 h).le
    · rw [hn2 h]; exact Nat.zero_le _
  have hq : ((BranchingSupport.n1 ν₀ + (P.r + 1) * (2 * p₀ + n₀) + (P.r + 1) * (P.r + 2) : ℕ) : ℝ) ≤
      d + (C₀ + 10) * ((2 * P.r + 2 : ℕ) : ℝ) ^ 3 := by
    have := (hmar Cg hG₃ P.k P.r n₀ p₀ _ d (by omega) hn₀ hp2 le_rfl hd0).2.2
    rw [add_assoc, Nat.cast_add, hn]
    linarith
  obtain ⟨bv, ga, h, hN, hN', hh⟩ := hnum Ch Cg hG₁ P lam _ _ ka b d _ hk hstd hint hd0 hgaps hq
  obtain ⟨hm1, hm2, -⟩ := hmar Cg hG₃ P.k P.r n₀ p₀ h d (by omega) hn₀ hp2 hh hd0
  obtain ⟨⟨hb1, hb2, -, -, hgok⟩, hfam⟩ := GlobalTheory.NumFam.num_fam _ _ _ _ _ _ _ _ _ hN
  have hb : 1 ≤ b := by linarith
  have hgap := (hfam ν₀ (by omega)).2.2.1
  rw [← hν] at hgap
  have hE := GlobalTheory.T.discreteSeries_KFinite_coeff_capelli_eigen_decay P.k P.r _ lam' (h / 2) R Wp Wq f hDS hgap hgok hf
  have hexp := GlobalTheory.T.discreteSeries_coefficient_expansion_bound_ball' (2 * |Ch|) hC P Wp Wq p lam b bv ga h _ (2 * p₀ + n₀) ν₀ R f
    hN hN' hTb hTb' le_rfl (hν ▸ hDS) hf
  have hreg := Formalism.FourierDecayAlt.P.regularity_at_place p f b _ _ (by linarith) hexp
  refine thmBpAt_mono hb (le_max_left _ _) ?_
  exact heig P Wp Wq p f b _ _ n₀ p₀ lam lam' hSN (hcases n₀ hn1 hn2) hp1 hp2 hE hm1
    (fun s => by linarith [habs s]) hreg
end GlobalTheory.BpDiscreteSeriesTwoInputs
