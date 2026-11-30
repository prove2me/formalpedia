-- Prove2me | solution 1 for PositivityTheory.UnitarySelfGeneration.RC.exists_scale
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T13:20:32.326495+00:00
-- url     : https://prove2.me/submissions/95a059e2-c7d6-4334-a934-a7a7a01f768e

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
import Theorems.hex_95.hex_f2.Thm_P2M_ReciprocityTheory_AnForm_M_add___822b92b3e7e3
import Theorems.hex_61.hex_25.Thm_PositivityTheory_UnitarySelfGeneration_CSnc_smooth_continuousAt
import Theorems.hex_96.hex_8a.Thm_PositivityTheory_UnitarySelfGeneration_HolomorphicMinorCharts_holo_continuousAt
import Theorems.hex_f1.hex_33.Thm_PositivityTheory_UnitarySelfGeneration_HolomorphicMinorCharts_holo_mono
import Theorems.hex_ff.hex_38.Thm_ReciprocityTheory_AnForm_M_isPotentialAdd
import Theorems.hex_e5.hex_2a.Thm_ReciprocityTheory_AnForm_M_isPotential_ofFun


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
theorem _root_.solution [CompactSpace X] {A : FinHolAtlas e X} {L : LocPot X} {s : X → X → ℂ} (hL : IsPotential A L)
    (hs : IsSection A L s) : ∃ L' : LocPot X, IsPotential A L' ∧ IsSection A L' s ∧ ∀ y, logNormSec L' s y ≤ 0 := by
  have hc : Continuous fun y => ‖s y y‖ * Real.exp (-L.φ y y) := by
    refine continuous_iff_continuousAt.mpr fun x => ?_
    refine ContinuousAt.congr (((holo_continuousAt (hs.1 x) (L.mem_U x)).norm).mul
      (CSnc.smooth_continuousAt (L.isOpen_U x) (hL.1 x) (L.mem_U x)).neg.rexp) ?_
    filter_upwards [(L.isOpen_U x).mem_nhds (L.mem_U x)] with y hy
    exact hs.2 x y y ⟨hy, L.mem_U y⟩
  obtain ⟨M, hM⟩ := (isCompact_range hc).bddAbove
  have hsm : A.Smooth fun _ => M := fun j => contDiffOn_const
  have key : ∀ x y, ‖s x y‖ * Real.exp (-(L + LocPot.ofFun fun _ => M).φ x y) =
      ‖s x y‖ * Real.exp (-L.φ x y) * Real.exp (-M) := fun x y => by
    rw [add_φ, neg_add, Real.exp_add, mul_assoc]
    rfl
  refine ⟨L + LocPot.ofFun fun _ => M, isPotentialAdd A _ _ hL (isPotential_ofFun A _ hsm),
    ⟨fun x => holo_mono (hs.1 x) fun y hy => hy.1, fun x x' y hy => ?_⟩, fun y => ?_⟩
  · rw [key, key, hs.2 x x' y ⟨hy.1.1, hy.2.1⟩]
  · unfold logNormSec
    rw [Real.log_nonpos_iff (by positivity), key, Real.exp_neg M, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
    have h1 : ‖s y y‖ * Real.exp (-L.φ y y) ≤ M := hM ⟨y, rfl⟩
    have := Real.add_one_le_exp M
    linarith
end PositivityTheory.UnitarySelfGeneration.RC
