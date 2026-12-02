-- Prove2me | solution 1 for PositivityTheory.Xgn.points_integral_small_limit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T18:11:48.772873+00:00
-- url     : https://prove2.me/submissions/8a825b75-da40-477f-9dc0-e13fc1a34b29

import Mathlib
import Definitions.hex_59.hex_8b.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_MetricsProjectionFormulaNef
import Definitions.hex_53.hex_0b.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_AnalyticSystemRegularityProperties
import Definitions.hex_03.hex_cb.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MongeAmpereIntegralCongrPotentials
import Definitions.hex_fe.hex_4b.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_DegreeInt
import Definitions.hex_57.hex_38.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_LogInt
import Definitions.hex_41.hex_1b.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_Pullback
import Definitions.hex_b2.hex_84.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridge
import Definitions.hex_ed.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRedF
import Definitions.hex_c2.hex_7c.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_PointsIntegralSmallLimit
import Theorems.hex_89.hex_ef.Thm_PositivityTheory_Xgn_SmallPotentialLimit_tendsto_base
import Theorems.hex_32.hex_eb.Thm_PositivityTheory_Xgn_SmallPotentialLimit_pts_eq
import Theorems.hex_49.hex_b4.Thm_GlobalTheory_CompanionTheory_Ar_PB_Inputs_convergenceSigned
import Theorems.hex_f7.hex_b3.Thm_GlobalTheory_CompanionTheory_Ar_PB_Inputs_resExists
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Filter Topology ReciprocityTheory.ChartRestriction.G.Geo GlobalTheory.CompanionTheory.Ar.PB
namespace PositivityTheory.Xgn
theorem _root_.solution : Inputs → ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (D : ℕ) (σ : Type) (S : AnSys D σ) (P : Ideal (MRing ι)) (Re : Realis S P) (a₀ : σ) (A : HermLine ι) (w : Fin D → σ), IsSmoothHerm A → A.a = (Re.ref a₀).a → (∀ x, Re.π x ∈ S.open' → Real.log (A.h (Re.R.lift x x)) = Real.log ((Re.ref a₀).h (Re.R.lift x x)) + S.ph a₀ (Re.π x)) → Tendsto (fun t => ptsIntegral P (pot fun j => Re.line (w j) t) (fun z => Real.log (A.h z) - Real.log ((Re.line a₀ t).h z))) (𝓝[>] 0) (𝓝 0) := by
  intro hI K _ ι _ D σ S P Re a₀ A w hA ha hph
  have h := (PositivityTheory.Xgn.SmallPotentialLimit.tendsto_base S hI.convergenceSigned a₀ w).const_mul (Re.deg : ℝ)
  rw [mul_zero] at h
  refine h.congr' ?_
  filter_upwards [Ioc_mem_nhdsGT (S.reg a₀).1] with t ht
  exact (PositivityTheory.Xgn.SmallPotentialLimit.pts_eq Re hI.resExists a₀ A w hA ha hph ht.1 ht.2).symm
end PositivityTheory.Xgn
