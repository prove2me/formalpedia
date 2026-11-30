-- Prove2me | solution 1 for PositivityTheory.UnitarySelfGeneration.RC.one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T13:20:45.862647+00:00
-- url     : https://prove2.me/submissions/ea9685e6-1562-4c51-97ad-0c5b03505127

import Definitions.hex_b9.hex_12.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsSncModel
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_d7.hex_62.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_Proportional
import Definitions.hex_51.hex_b2.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_IsOpenHoloPreimage
import Definitions.hex_76.hex_0b.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_RSnc
import Definitions.hex_02.hex_d7.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_REnlarge
import Definitions.hex_1a.hex_e4.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_FderivAffCoordZero
import Definitions.hex_43.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffAtOfIsPotential
import Definitions.hex_36.hex_d3.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SingularWeightMonotoneRegularizationStatement
import Definitions.hex_e8.hex_ec.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_RCombine
import Theorems.hex_1b.hex_46.Thm_PositivityTheory_UnitarySelfGeneration_RC_section_pull
import Theorems.hex_5f.hex_9e.Thm_GlobalTheory_CompanionTheory_Ar_PB_Inputs_pullback
import Theorems.hex_5d.hex_4a.Thm_GlobalTheory_T_singular_weight_monotone_regularization
import Theorems.hex_a5.hex_1a.Thm_PositivityTheory_UnitarySelfGeneration_r_enlarge
import Theorems.hex_05.hex_63.Thm_ReciprocityTheory_AnForm_M_isPotentialPullback


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P GlobalTheory.CompanionTheory.Ar.Cmp GlobalTheory.CompanionTheory.Ar.PB Filter Topology
open ReciprocityTheory.ChartRestriction.G.AI.I1 (IsBlockMap pullDeg)
open PositivityTheory PositivityTheory.UnitarySelfGeneration
open PositivityTheory.UnitarySelfGeneration.RC
open HolomorphicMinorCharts
variable {e e' : ℕ} {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
namespace PositivityTheory.UnitarySelfGeneration.RC
theorem _root_.solution (hPull : PullbackStatement) {D : ℕ} [CompactSpace Y] [T2Space Y] {B : FinHolAtlas D Y} {Θ : LocPot Y}
    (hΘ : IsPotential B Θ) (hΘ' : IsPosPot B Θ) {σ : Type} (S : AnSys D σ) {π : Y → S.X} (h : HoloMap B S.A π)
    {n : ℕ} {m : Fin n → ℕ} {W : Fin n → Set Y}
    (hsnc : IsSNC B (S.L.pullback π h.1) (fun x y => S.s (π x) (π y)) m W) {L : LocPot Y} {s : Y → Y → ℂ}
    (hb : bdry (fun x y => S.s (π x) (π y)) ⊆ bdry s)
    (hr : ∀ y, y ∉ bdry s → rW (S.L.pullback π h.1) (fun x y => S.s (π x) (π y)) y ≤ rW L s y) (a : σ) :
    ∃ C' t' : ℝ, 0 < t' ∧ ∀ C₅ C t₀ : ℝ, 0 ≤ C₅ → S.C₅ ≤ C₅ → |C'| ≤ C → 0 < t₀ → t₀ ≤ t' → t₀ ≤ Real.exp (-1) →
      IsSingWeight B L s ((S.th a).pullback π h.1) (S.ph a ∘ π) C₅ ∧
      IsRegFamily B Θ L s ((S.th a).pullback π h.1) (S.ph a ∘ π) (fun t => S.phT a t ∘ π) C t₀ ∧
      IsRegFamilyC2 B s (S.ph a ∘ π) (fun t => S.phT a t ∘ π) := by
  obtain ⟨C', t', h1, h2, h3⟩ := hPull S.A B π h S.Θ S.L Θ S.s S.m S.W m W S.potΘ S.posΘ hΘ hΘ' S.potL S.sec S.snc
    S.norm_le hsnc (S.th a) (S.ph a) (S.phT a) S.C₅ S.C S.t₀ (S.sing a) (S.reg a) (S.c2 a)
  have hn : ∀ y, logNormSec (S.L.pullback π h.1) (fun x y => S.s (π x) (π y)) y ≤ 0 := fun y => S.norm_le (π y)
  obtain ⟨m1, m2, -⟩ := GlobalTheory.T.singular_weight_monotone_regularization D Y B Θ _ _ n m W (isPotentialPullback S.A B π h _ S.potL)
    (section_pull h S.sec) hsnc hn hΘ hΘ'
  refine ⟨C', t', h2.1, fun C₅ C t₀ a1 a2 a3 a4 a5 a6 => ?_⟩
  exact r_enlarge D Y B Θ _ L _ s _ _ _ C₅ C t₀ a1 ((abs_nonneg _).trans a3) a6 hn hb hr (m1 _ _ _ _ a2 h1)
    (m2 _ _ _ _ _ _ _ a3 a4 a5 a6 h2 h1.1) h3
end PositivityTheory.UnitarySelfGeneration.RC
