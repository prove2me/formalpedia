-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.isSingWeight_of_logGrowth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T23:21:02.826806+00:00
-- url     : https://prove2.me/submissions/61265933-050e-4510-aff4-b97810366482

import Mathlib
import Definitions.hex_8b.hex_9c.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsTwiceDifferentiableAt
import Definitions.hex_19.hex_15.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_CompRightEqZero
import Definitions.hex_1b.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_Antisymmetric_Statements
import Definitions.hex_9e.hex_60.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshExt
import Definitions.hex_92.hex_cc.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshBasic
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_57.hex_38.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_LogInt
import Definitions.hex_3c.hex_fa.Def_ReciprocityTheory_AnalyticForms_LeviForms_TailCut
import Definitions.hex_3e.hex_47.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SingularPotentialLogGrowthPsh
import Theorems.hex_26.hex_4a.Thm_GlobalTheory_CompanionTheory_Ar_PB_localBound
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_c4.hex_d7.Thm_ReciprocityTheory_AnForm_P_rW_ge
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights
open scoped ComplexOrder
namespace GlobalTheory.CompanionTheory.Ar.PB
theorem _root_.solution : ∀ (e : ℕ) (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X] (A : FinHolAtlas e X) (L : LocPot X) (s : X → X → ℂ) (nb : ℕ) (m : Fin nb → ℕ) (W : Fin nb → Set X), IsPotential A L → IsSection A L s → IsSNC A L s m W → (∀ y, logNormSec L s y ≤ 0) → ∀ (th : LocPot X) (u : X → ℝ) (C₁ : ℝ), IsPotential A th → A.SmoothOn (bdry s)ᶜ u → IsPshOn A (bdry s)ᶜ (th + LocPot.ofFun u) → (∀ y ∉ bdry s, |u y| ≤ C₁ * Real.log (rW L s y)) → ∃ C₅, IsSingWeight A L s th u C₅ := by
  intro e X _ _ _ A L s nb m W hL hS hSNC hn th u C₁ hth hu hpsh hC
  choose V hVo hxV B hB using localBound A L s m W hL hS hSNC hn th u C₁ hth hu hpsh hC
  obtain ⟨t, ht⟩ := CompactSpace.elim_nhds_subcover V fun x => (hVo x).mem_nhds (hxV x)
  refine ⟨|C₁| + ∑ x ∈ t, |B x|, hth, hu, hpsh, fun y hy => ?_⟩
  have hS0 : 0 ≤ ∑ x ∈ t, |B x| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have he1 : 1 ≤ Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ); linarith
  have hlogr : 0 ≤ Real.log (rW L s y) := Real.log_nonneg (by linarith [rW_ge L s hn y])
  constructor
  · have h1 := hC y hy
    have h2 : C₁ * Real.log (rW L s y) ≤ (|C₁| + ∑ x ∈ t, |B x|) * Real.log (rW L s y) :=
      mul_le_mul_of_nonneg_right (by linarith [le_abs_self C₁]) hlogr
    linarith [neg_abs_le (u y)]
  · have hy' : y ∈ (⊤ : Set X) := trivial
    rw [← ht] at hy'
    simp only [Set.mem_iUnion, exists_prop] at hy'
    obtain ⟨x, hx, hyx⟩ := hy'
    have h1 := hB x y hyx hy
    have h2 : |B x| ≤ ∑ x ∈ t, |B x| :=
      Finset.single_le_sum (f := fun x => |B x|) (fun _ _ => abs_nonneg _) hx
    linarith [le_abs_self (B x), abs_nonneg C₁]
end GlobalTheory.CompanionTheory.Ar.PB
