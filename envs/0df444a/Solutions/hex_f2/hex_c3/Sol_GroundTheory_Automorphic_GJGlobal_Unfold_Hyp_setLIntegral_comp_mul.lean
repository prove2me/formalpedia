-- Prove2me | solution 1 for GroundTheory.Automorphic.GJGlobal.Unfold.Hyp.setLIntegral_comp_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T13:37:22.629485+00:00
-- url     : https://prove2.me/submissions/1b11e7a9-f7fd-4522-9f06-5ed10386eba5

import Mathlib
import Definitions.hex_fa.hex_53.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalUnfoldCount

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Function
open scoped ENNReal
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.GJGlobal
noncomputable section
open GroundTheory.Automorphic.GJGlobal.Unfold
variable {G : Type*} [Group G] [MeasurableSpace G]
  {V : Type*} [AddCommGroup V] [MeasurableSpace V]
set_option linter.unusedSectionVars false
variable [MeasurableMul G] [MeasurableMul₂ G] [MeasurableAdd V] [MeasurableNeg V]
  {ν : Measure V} [ν.IsAddLeftInvariant] [ν.IsNegInvariant] [SFinite ν]
  {μ : Measure G} [μ.IsMulLeftInvariant] [SFinite μ]
  {u : V → G} {L : AddSubgroup V} {D : Set V} {Λ : Subgroup G} {E : Set G} {S : G → V →+ V}
  [Countable Λ] [Countable L]
open GroundTheory.Automorphic.GJGlobal.Unfold.Hyp
namespace GroundTheory.Automorphic.GJGlobal.Unfold.Hyp
theorem _root_.solution (h : Hyp ν u L D Λ E S) (X : V) (H : G → ℝ≥0∞) :
    ∫⁻ g in E, H (u X * g) ∂μ = ∫⁻ g, E.indicator 1 (u (-X) * g) * H g ∂μ := by
  rw [← lintegral_indicator h.measurableSet_E,
    ← lintegral_mul_left_eq_self (fun g => E.indicator 1 (u (-X) * g) * H g) (u X)]
  refine lintegral_congr fun g => ?_
  simp only [← mul_assoc]
  rw [← h.map_add, neg_add_cancel, h.map_zero, one_mul]
  by_cases hg : g ∈ E <;> simp [hg]
end GroundTheory.Automorphic.GJGlobal.Unfold.Hyp
