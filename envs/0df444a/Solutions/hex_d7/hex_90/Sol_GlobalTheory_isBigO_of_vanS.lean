-- Prove2me | solution 1 for GlobalTheory.isBigO_of_vanS
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T23:38:02.512755+00:00
-- url     : https://prove2.me/submissions/d422b324-63ab-4323-8794-23bab9ec1567

import Mathlib
import Definitions.hex_bd.hex_c0.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_LocalUnfoldBStatementHolds
import Definitions.hex_0c.hex_b2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_CuspidalExponentialDecay
import Definitions.hex_a6.hex_ac.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpStatementPfK
import Definitions.hex_8d.hex_da.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_Generic
import Definitions.hex_16.hex_93.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_NormLeOfDet
import Definitions.hex_8b.hex_59.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_HolomorphicBoundOfWeightedL2Statement
import Definitions.hex_a5.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_HolomorphicIsBigOOfHalfPowerBoundStatement
import Definitions.hex_ee.hex_73.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_LintegralNormLtTop
import Theorems.hex_19.hex_be.Thm_GlobalTheory_IntegralToOrder_lintegral_norm_lt_top
import Theorems.hex_0f.hex_d5.Thm_GlobalTheory_IntegralToOrder_sum_sq_upper
import Theorems.hex_40.hex_13.Thm_GlobalTheory_OrderToIntegral_sum_sq_lower
import Theorems.hex_6d.hex_59.Thm_GlobalTheory_T_holomorphic_bound_of_weighted_L2
import Theorems.hex_21.hex_cb.Thm_GlobalTheory_T_holomorphic_isBigO_of_half_power_bound
import Theorems.hex_30.hex_b2.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_oneF_mem
import Theorems.hex_d2.hex_5d.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_rmul_oneF
import Theorems.hex_d3.hex_58.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_FundSetPf_lact_one
import Theorems.hex_a0.hex_d4.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_cpt_diff
import Theorems.hex_f0.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_cpt_zero
import Theorems.hex_c6.hex_cf.Thm_ReciprocityTheory_ChartRestriction_G_FD_FourierCoefficientDomain_isOpen_dom
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates MeasureTheory Topology GlobalTheory.Shares
open scoped ContDiff ENNReal Matrix
open GlobalTheory
theorem solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (r : ℕ) (X : Data E r)
    (Xa : ArchInM X) (Fl : FlatM X Xa) (a : ℕ) (g : Frame X.Ψ r → ℂ), DifferentiableOn ℂ g X.dom →
    VanS X Fl.xs Fl.s a g →
    ∀ j, (fun z : V (nd X) => g (cpt X (Fl.xs j) z)) =O[𝓝 0] fun z => ‖z‖ ^ a := by
  intro E _ _ _ r X Xa Fl a g hg hV j
  have hn : 0 < nd X := lt_of_lt_of_le (by norm_num) Xa.n_ge
  have hw0 : X.IsSec Xa.L Fl.w0 := Fl.weightForm_vanishes.1.1.1
  have hs : ∀ k, X.IsSec Xa.L (Fl.s k) := fun k => (Fl.s_van k).1.1.1
  have hs0 : ∀ k, Fl.s k (Fl.xs j) = 0 :=
    (Fl.S_eq _ (Fl.xs_mem j)).2 ⟨j, 1, X.Γ.one_mem, ExtFPf.oneF X, ExtFPf.oneF_mem X, by
      rw [FundSetPf.lact_one, ExtFPf.rmul_oneF]⟩
  have hdom : X.dom ∈ 𝓝 (cpt X (Fl.xs j) 0) := by
    rw [IW.cpt_zero]
    exact (FourierCoefficientDomain.isOpen_dom X).mem_nhds (Fl.xs_mem j)
  have hcd : Differentiable ℂ (cpt X (Fl.xs j)) := IW.cpt_diff X (Fl.xs j)
  have hat : ∀ P : Frame X.Ψ r → ℂ, DifferentiableOn ℂ P X.dom →
      DifferentiableAt ℂ (fun z : V (nd X) => P (cpt X (Fl.xs j) z)) 0 := fun P hP =>
    (hP.differentiableAt hdom).comp 0 (hcd 0)
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp only [pow_zero]
    exact (hat g hg).continuousAt.tendsto.isBigO_one ℝ
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.1 (hcd.continuous.continuousAt.preimage_mem_nhds hdom)
  have hgd : DifferentiableOn ℂ (fun z : V (nd X) => g (cpt X (Fl.xs j) z)) (Metric.ball 0 δ) :=
    hg.comp hcd.differentiableOn fun z hz => hsub hz
  obtain ⟨c, hc, hlo⟩ := OrderToIntegral.sum_sq_lower
    (w := fun z => Fl.w0 (cpt X (Fl.xs j) z)) (s := fun k z => Fl.s k (cpt X (Fl.xs j) z)) hn
    (hat _ hw0.1).continuousAt
    (by simpa only [IW.cpt_zero] using Fl.w0_ne j) (by simpa only [IW.cpt_zero] using hs0)
    (Fl.coord j)
  obtain ⟨B, hB, hup⟩ := IntegralToOrder.sum_sq_upper
    (s := fun k z => Fl.s k (cpt X (Fl.xs j) z)) (fun k => hat _ (hs k).1)
    (by simpa only [IW.cpt_zero] using hs0)
  obtain ⟨ρ, hρ, hint⟩ := hV j
  have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hn0 : (0 : ℝ) ≤ nd X := Nat.cast_nonneg _
  obtain ⟨ε, hε, hεδ, hint'⟩ := IntegralToOrder.lintegral_norm_lt_top
    (g := fun z => g (cpt X (Fl.xs j) z)) hn hc hB (by linarith) hρ hδ hlo hup hint
  have hexp : (a : ℝ) + (nd X : ℝ) - 1 / 2 = ((a : ℝ) - 1 / 2) + (nd X : ℝ) := by ring
  rw [hexp] at hint'
  have hgε := hgd.mono (Metric.ball_subset_ball hεδ)
  obtain ⟨C, η, hη, hb⟩ := GlobalTheory.T.holomorphic_bound_of_weighted_L2 (nd X) _ ε ((a : ℝ) - 1 / 2) hε (by linarith) hgε hint'
  exact GlobalTheory.T.holomorphic_isBigO_of_half_power_bound (nd X) a _ (min ε η) C hn (lt_min hε hη)
    (hgε.mono (Metric.ball_subset_ball (min_le_left _ _)))
    fun z hz0 hz => hb z hz0 (lt_of_lt_of_le hz (min_le_right _ _))
