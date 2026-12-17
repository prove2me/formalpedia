-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Plug.Count.small_shift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T10:13:15.018794+00:00
-- url     : https://prove2.me/submissions/87bd3c6c-1061-4bd8-875e-e0438e40d2ad

import Mathlib
import Definitions.hex_99.hex_b8.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Geometry__NefRR_f3eaf21d18fd7df8
import Definitions.hex_63.hex_41.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ModelSmall
import Definitions.hex_34.hex_d0.Def_Development_AutomorphicSpectrum_Statements_TowerExistence_GoodTowerExistsX
import Definitions.hex_cb.hex_cb.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_VolumeInputs
import Definitions.hex_4e.hex_0f.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_OverLaUnique
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterNamed
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_6b.hex_14.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_StrictWeightGrowthBoundStatement
import Definitions.hex_fe.hex_44.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ArithmeticDegreePositiveHermStatement
import Definitions.hex_5b.hex_21.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_WeightThresholdLimitCoefficientsStatement
import Definitions.hex_7f.hex_1f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PNefOnGenericOfSemipos
import Definitions.hex_65.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSectionBounded
import Definitions.hex_4e.hex_e9.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PMetricMaxComparison
import Definitions.hex_30.hex_bd.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FullIntersectionHeightBound
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_95.hex_0f.Thm_GlobalTheory_IsAnalyticGroupChart_exp_log
import Theorems.hex_65.hex_46.Thm_GlobalTheory_UT_SmallPoint_Ev_mul_pow
import Theorems.hex_59.hex_51.Thm_GlobalTheory_ZH_GlobalGen_IsSec_mul_pow
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_0a.hex_27.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_exp_log


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology
open Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Rec GlobalTheory.CompanionTheory.Ar.Plug
attribute [-instance] GlobalTheory.CompHt.fintypePsi
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Plug GlobalTheory.CompanionTheory.Ar.Plug.Count
namespace GlobalTheory.CompanionTheory.Ar.Plug.Count
theorem _root_.solution {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
    {y : (Σ k, ι k) → Ω} {A : HermLine ι} {τ q : ℕ} {s : Ω} {c : ℝ} (hτ : 0 < τ) (hq : 0 < q) (hc : 0 < c)
    (h : GroundTheory.Heights₂.Heights.HilbertSamuel.IsBoundedH (mCoordIdeal y) y A τ c s) :
    ∃ t : ℝ, IsSmallH (mCoordIdeal y) y (Small.shiftH A (q * t)) τ s := by
  refine ⟨Real.log c / (τ * q), ?_⟩
  intro dg dh g h' z hg hh hdeg he hz
  have h0 := h dg dh g h' z hg hh hdeg he hz
  have hτ' : (τ : ℝ) ≠ 0 := by positivity
  have hq' : (q : ℝ) ≠ 0 := by positivity
  have e1 : (Small.shiftH A ((q : ℝ) * (Real.log c / (τ * q)))).h z ^ τ = c * A.h z ^ τ := by
    show (Real.exp ((q : ℝ) * (Real.log c / (τ * q))) * A.h z) ^ τ = _
    rw [mul_pow, ← Real.exp_nat_mul]
    have : (τ : ℝ) * ((q : ℝ) * (Real.log c / (τ * q))) = Real.log c := by field_simp
    rw [this, Real.exp_log hc]
  rw [e1]
  calc _ ≤ _ := h0
    _ = _ := by ring
end GlobalTheory.CompanionTheory.Ar.Plug.Count
