-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Giv.MuLimit.core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T02:16:52.578375+00:00
-- url     : https://prove2.me/submissions/3a7f2e06-31b2-4977-a27f-4a4695c5cc1a

import Mathlib
import Definitions.hex_29.hex_7c.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsMuMeasureLimit
import Definitions.hex_99.hex_b5.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PMuMeasureLimit
import Definitions.hex_10.hex_e9.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PVertFactorPos
import Definitions.hex_19.hex_2d.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PVertFactorSmooth
import Definitions.hex_f7.hex_ef.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PMuRegSmooth
import Definitions.hex_fe.hex_e2.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_MaMeasureA
import Definitions.hex_cf.hex_1a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MixedIntegralTendstoOffDivisorStatement
import Definitions.hex_47.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsMeasurableDominatingFunctionStatement
import Definitions.hex_5c.hex_d9.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LocalSectionOfPotentialOnModelStatement
import Definitions.hex_4c.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RegularChartDataPropertiesStatement
import Definitions.hex_a2.hex_51.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LocalHolomorphicSectionOfPotentialStatement
import Definitions.hex_c6.hex_59.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MixedIntegralModelFormulaStatement
import Definitions.hex_63.hex_21.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RegularizedWeightPshAndBoundsStatement
import Definitions.hex_5f.hex_04.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RegularizedWeightTendstoC2Statement
import Definitions.hex_b0.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MeasureLimitStatementHolds
import Theorems.hex_ee.hex_62.Thm_GlobalTheory_CompanionTheory_Ar_Giv_MuLimit_rsmul_one
import Theorems.hex_f7.hex_ac.Thm_GlobalTheory_CompanionTheory_Ar_Giv_MuLimit_dens_nonneg
import Theorems.hex_4a.hex_04.Thm_GlobalTheory_CompanionTheory_Ar_Giv_MuLimit_rel_reg
import Theorems.hex_e2.hex_a1.Thm_GlobalTheory_CompanionTheory_Ar_Giv_MuLimit_rel_line
import Theorems.hex_f0.hex_a3.Thm_GlobalTheory_CompanionTheory_Ar_Giv_MuLimit_chart_aesm
import Theorems.hex_51.hex_29.Thm_GlobalTheory_CompanionTheory_Ar_Giv_Push_DCont_ReHolAt_add
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_71.hex_a4.Thm_GlobalTheory_T_local_holomorphic_section_of_potential
import Theorems.hex_45.hex_b5.Thm_GlobalTheory_T_local_section_of_potential_on_model
import Theorems.hex_cb.hex_45.Thm_GlobalTheory_T_mixed_integral_model_formula
import Theorems.hex_37.hex_b0.Thm_GlobalTheory_T_mixed_integral_tendsto_off_divisor
import Theorems.hex_55.hex_dd.Thm_GlobalTheory_T_regular_chart_data_properties
import Theorems.hex_41.hex_5a.Thm_GlobalTheory_T_regularized_weight_psh_and_bounds
import Theorems.hex_6a.hex_6c.Thm_GlobalTheory_T_regularized_weight_tendsto_C2
import Theorems.hex_04.hex_f6.Thm_GlobalTheory_altRestrictScalars_apply
import Theorems.hex_b4.hex_b7.Thm_GlobalTheory_dlogWedge_empty
import Theorems.hex_12.hex_20.Thm_GlobalTheory_fracKaehlerBasis_apply
import Theorems.hex_1f.hex_47.Thm_GlobalTheory_jacAlt_apply
import Theorems.hex_7f.hex_35.Thm_GlobalTheory_ordTop_vw_zero
import Theorems.hex_49.hex_1b.Thm_GlobalTheory_topFormCoeff_topFormGen
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_bd.hex_b1.Thm_GroundTheory_Arith_Toric_LowerBound_mono
import Theorems.hex_9a.hex_c6.Thm_P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b
import Theorems.hex_4a.hex_37.Thm_P2M_GlobalTheory_formMap__Multi_014b852379ac
import Theorems.hex_47.hex_57.Thm_P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_d8.hex_94.Thm_ReciprocityTheory_CA_ModDepthGE_mono
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.altRestrictScalars_apply
attribute [local simp] GlobalTheory.dlogWedge_empty
attribute [local simp] GlobalTheory.fracKaehlerBasis_apply
attribute [local simp] GlobalTheory.jacAlt_apply
attribute [local simp] GlobalTheory.ordTop_vw_zero
attribute [local simp] GlobalTheory.topFormCoeff_topFormGen
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b
attribute [local simp] P2M_GlobalTheory_formMap__Multi_014b852379ac
attribute [local simp] P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Giv GlobalTheory.CompanionTheory.Ar.Giv.MuLimit
open MvPolynomial MeasureTheory Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.ChartRestriction.G.Geo
  GroundTheory.Heights₂.Heights.LowerBoundFree
variable {II : IntersectionSystem} {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {K : Type} [Fintype K] {ι : K → Type}
  [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω] [Algebra ℚ Ω] {E : Ψ → Type} [∀ τ, AddCommGroup (E τ)]
  [∀ τ, Module Ω (E τ)] {D : ComponentData II Ψ K ι Ω E} {O Lt : Type} [CommRing O] [AddCommGroup Lt] [Module O Lt]
namespace GlobalTheory.CompanionTheory.Ar.Giv.MuLimit
theorem _root_.solution (X : ComponentSetting D O Lt) (B : ℕ) (Q : (((k : K) → ι k) → ℂ) →ₗ[ℂ] (Fin (D.n + 1) → ℂ))
    (hQ : IsGoodProj (mCoordIdeal D.y) Q) (g : ((Σ k, ι k) → ℂ) → ℝ) (G₀ : X.M.Xc → ℝ) (Cg : ℝ)
    (hm : @Measurable X.M.Xc ℝ (borel X.M.Xc) _ (X.S.R.Yo.indicator G₀))
    (hb : ∀ x ∈ X.S.R.Yo, |G₀ x| ≤ Cg + Cg * Real.log (X.S.R.r x))
    (hg : ∀ z ∈ mcPts (mCoordIdeal D.y), X.M.proj z ∈ X.S.R.Yo → g z = G₀ (X.M.proj z)) :
    MIntegrable X.M.atlas (fun _ : Fin D.n => X.S.R.th + LocPot.ofFun X.S.R.ph) G₀ ∧
    ptsIntegralAt (mCoordIdeal D.y) Q (fun _ z => Real.log ((muLine X.H).h z)) g =
      mInt X.M.atlas (fun _ : Fin D.n => X.S.R.th + LocPot.ofFun X.S.R.ph) G₀ ∧
    Tendsto (fun t => ptsIntegralAt (mCoordIdeal D.y) Q (fun _ z => Real.log ((muReg X.H X.S B t).h z)) g)
      (𝓝[>] 0) (𝓝 (mInt X.M.atlas (fun _ : Fin D.n => X.S.R.th + LocPot.ofFun X.S.R.ph) G₀)) ∧
    (∀ j, volume ((X.M.atlas.chart j).target ∩ (X.M.atlas.chart j).symm ⁻¹' X.S.R.Yoᶜ) = 0) ∧
    (∀ j, ∀ y ∈ (X.M.atlas.chart j).target, (X.M.atlas.chart j).symm y ∈ X.S.R.Yo →
      0 ≤ locDens X.M.atlas (fun _ : Fin D.n => X.S.R.th + LocPot.ofFun X.S.R.ph) j y) := by
  obtain ⟨Θ, hΘp, hΘr⟩ := GlobalTheory.T.local_holomorphic_section_of_potential K ι (mCoordIdeal D.y) D.n X.M D.A' D.A'_pos.1
  have hΘpos := GlobalTheory.T.local_section_of_potential_on_model II Ψ K ι Ω E D X.M Θ hΘp hΘr
  obtain ⟨hPshOn, ⟨C1, hC1⟩, hPsh⟩ := GlobalTheory.T.regularized_weight_psh_and_bounds K ι (mCoordIdeal D.y) D.n X.M D.Xo (muLine X.H) X.S Θ
    X.S_tied hΘp hΘpos
  obtain ⟨hop, hnull, -, -⟩ := GlobalTheory.T.regular_chart_data_properties D.n X.M.Xc X.M.atlas X.S.R
  have hc2 := GlobalTheory.T.regularized_weight_tendsto_C2 K ι (mCoordIdeal D.y) D.n X.M D.Xo (muLine X.H) X.S X.S_tied
  set C : ℝ := |C1| + |X.S.R.Clog| + |Cg| with hC
  have hC0 : 0 ≤ C := by positivity
  have hlog : ∀ x ∈ X.S.R.Yo, 0 ≤ Real.log (X.S.R.r x) := fun x hx => Real.log_nonneg (X.S.R.one_le_r x hx)
  have hconv := GlobalTheory.T.mixed_integral_tendsto_off_divisor D.n X.M.Xc X.M.atlas X.S.R Θ hΘp hΘpos (fun _ => X.S.R.th)
    (fun _ => X.S.R.ph) (fun _ t => X.S.regWeight t) G₀ (fun _ => G₀) C (fun _ => X.S.R.th_pot)
    (fun _ => X.S.R.ph_smooth) ?_ ?_ ?_ ?_
  · obtain ⟨hI, hIt, hT⟩ := hconv
    have hae := chart_aesm X.M.atlas X.S.R.Yo G₀ hm hnull
    have hnull' : ∀ j, volume ((X.M.atlas.chart j).target ∩ (X.M.atlas.chart j).symm ⁻¹' (X.S.R.Yoᶜ ∪ ∅)) = 0 := by
      intro j
      rw [Set.union_empty]
      exact hnull j
    have hN : IsPtsNull (mCoordIdeal D.y) D.n ∅ := by
      intro Ψ' _
      simp
    have hgz : ∀ z ∈ mcPts (mCoordIdeal D.y), z ∉ (∅ : Set ((Σ k, ι k) → ℂ)) → X.M.proj z ∈ X.S.R.Yo →
        X.M.proj z ∉ (∅ : Set X.M.Xc) → g z = G₀ (X.M.proj z) := fun z hz _ hY _ => hg z hz hY
    have hsmL : ∀ (_ : Fin D.n) (x : X.M.Xc), X.M.atlas.SmoothOn ((X.S.R.th + LocPot.ofFun X.S.R.ph).U x ∩ X.S.R.Yo)
        ((X.S.R.th + LocPot.ofFun X.S.R.ph).φ x) := by
      intro _ x j
      have h1 := (X.S.R.th_pot.1 x j).mono (t := (X.M.atlas.chart j).target ∩ (X.M.atlas.chart j).symm ⁻¹'
        ((X.S.R.th + LocPot.ofFun X.S.R.ph).U x ∩ X.S.R.Yo)) fun y hy => ⟨hy.1, hy.2.1.1⟩
      have h2 := (X.S.R.ph_smooth j).mono (t := (X.M.atlas.chart j).target ∩ (X.M.atlas.chart j).symm ⁻¹'
        ((X.S.R.th + LocPot.ofFun X.S.R.ph).U x ∩ X.S.R.Yo)) fun y hy => ⟨hy.1, hy.2.2⟩
      exact h1.add h2
    have pushL := GlobalTheory.T.mixed_integral_model_formula K ι (mCoordIdeal D.y) D.n X.M Q X.S.R.Yo ∅ ∅ (fun _ => 1) (fun _ => muLine X.H)
      (fun _ => X.S.R.th + LocPot.ofFun X.S.R.ph) g G₀ D.arith hQ hop hnull' hN hsmL
      (fun _ x y₀ hy => rel_line X x y₀ hop hy) hgz hae
    refine ⟨hI, ?_, ?_, hnull, fun j y hy hY => dens_nonneg _ _ hop hPshOn j hy hY⟩
    · simpa only [one_mul] using (pushL.2.2 hI).2
    · refine hT.congr' ?_
      filter_upwards [hIt, hC1] with t ht htC
      have hsmR : ∀ (_ : Fin D.n) (x : X.M.Xc), X.M.atlas.SmoothOn ((X.S.R.th + LocPot.ofFun (X.S.regWeight t)).U x ∩ X.S.R.Yo)
          ((X.S.R.th + LocPot.ofFun (X.S.regWeight t)).φ x) := by
        intro _ x j
        have h1 := (X.S.R.th_pot.1 x j).mono (t := (X.M.atlas.chart j).target ∩ (X.M.atlas.chart j).symm ⁻¹'
          ((X.S.R.th + LocPot.ofFun (X.S.regWeight t)).U x ∩ X.S.R.Yo)) fun y hy => ⟨hy.1, hy.2.1.1⟩
        have h2 := (htC.1 j).mono (t := (X.M.atlas.chart j).target ∩ (X.M.atlas.chart j).symm ⁻¹'
          ((X.S.R.th + LocPot.ofFun (X.S.regWeight t)).U x ∩ X.S.R.Yo)) fun y hy => ⟨hy.1, Set.mem_univ _⟩
        exact h1.add h2
      have pushR := GlobalTheory.T.mixed_integral_model_formula K ι (mCoordIdeal D.y) D.n X.M Q X.S.R.Yo ∅ ∅ (fun _ => 1)
        (fun _ => muReg X.H X.S B t) (fun _ => X.S.R.th + LocPot.ofFun (X.S.regWeight t)) g G₀ D.arith hQ hop
        hnull' hN hsmR (fun _ x y₀ hy => rel_reg X B t x y₀ hop hy) hgz hae
      have := (pushR.2.2 ht).2
      simp only [one_mul] at this
      exact this.symm
  · have hP1 := hPsh 1 one_pos
    filter_upwards [hC1, hP1] with t ht hp
    intro _
    refine ⟨ht.1, ?_, fun x hx => ?_⟩
    · rw [rsmul_one] at hp
      exact hp
    · have h1 := (ht.2 x hx).1
      have h2 := (ht.2 x hx).2
      have h3 := X.S.R.ph_ge x hx
      have hL := hlog x hx
      have hC1C : C1 ≤ C := by
        have := le_abs_self C1
        have := abs_nonneg X.S.R.Clog
        have := abs_nonneg Cg
        linarith
      have hCl : |X.S.R.Clog| ≤ C := by
        have := abs_nonneg C1
        have := abs_nonneg Cg
        linarith
      have hCL : 0 ≤ C * Real.log (X.S.R.r x) := mul_nonneg hC0 hL
      have h4 : X.S.R.Clog * Real.log (X.S.R.r x) ≤ C * Real.log (X.S.R.r x) :=
        mul_le_mul_of_nonneg_right ((le_abs_self _).trans hCl) hL
      refine ⟨abs_le.2 ⟨?_, ?_⟩, ?_⟩
      · nlinarith
      · linarith
      · linarith
  · intro _ j K' hK' hKc
    exact hc2 j K' hK' hKc
  · refine Filter.Eventually.of_forall fun _ => ⟨hm, fun x hx => ?_⟩
    have hL := hlog x hx
    have hCg : Cg ≤ C := by
      have := le_abs_self Cg
      have := abs_nonneg C1
      have := abs_nonneg X.S.R.Clog
      linarith
    have := mul_le_mul_of_nonneg_right hCg hL
    linarith [hb x hx]
  · intro K' _ _
    intro u hu
    exact Filter.Eventually.of_forall fun _ x _ => by simpa using mem_uniformity_of_eq hu rfl
end GlobalTheory.CompanionTheory.Ar.Giv.MuLimit
