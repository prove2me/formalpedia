-- Prove2me | solution 1 for GlobalTheory.LatticeQuotUniq.fibreMeasure_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T09:36:10.541857+00:00
-- url     : https://prove2.me/submissions/797a891e-5271-46f6-bab5-719a3b52545c

import Mathlib
import Definitions.hex_b7.hex_ed.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_RightInvariantOfCovolume
import Definitions.hex_eb.hex_96.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_InvariantProbabilityLatticeQuotientUnique

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped Pointwise Topology ENNReal
open GlobalTheory GlobalTheory.LatticeQuotUniq
open GlobalTheory.AutQuotCheck
variable {G : Type} [Group G] [MeasurableSpace G] (Γ : Subgroup G)
namespace GlobalTheory.LatticeQuotUniq
theorem _root_.solution (g : G) {A : Set G} (hA : MeasurableSet A) :
    fibreMeasure Γ (cls Γ g) A = ∑' γ : Γ, A.indicator (1 : G → ℝ≥0∞) ((γ : G) * g) := by
  show (Measure.sum fun γ : Γ => Measure.dirac ((γ : G) * g)) A = _
  rw [Measure.sum_apply _ hA]
  simp only [Measure.dirac_apply' _ hA]
end GlobalTheory.LatticeQuotUniq
