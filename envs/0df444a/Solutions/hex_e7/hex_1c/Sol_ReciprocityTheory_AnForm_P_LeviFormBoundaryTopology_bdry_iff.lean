-- Prove2me | solution 1 for ReciprocityTheory.AnForm.P.LeviFormBoundaryTopology.bdry_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T08:56:01.265826+00:00
-- url     : https://prove2.me/submissions/369ab828-a3e4-4af1-b148-7fed61c2da20

import Definitions.hex_bd.hex_4f.Def_ReciprocityTheory_AnalyticForms_LeviForms_IsRegFamilyInhabitStatement
import Definitions.hex_8b.hex_a1.Def_ReciprocityTheory_AnalyticForms_LeviForms_TailCutA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.P ReciprocityTheory.AnForm.P.LeviFormBoundaryTopology
open MeasureTheory ReciprocityTheory.AnForm.M FinHolAtlas Filter Topology
open scoped ContDiff
noncomputable section
namespace ReciprocityTheory.AnForm.P.LeviFormBoundaryTopology
theorem _root_.solution {e : ℕ} {X : Type} [TopologicalSpace X] {A : FinHolAtlas e X} {L : LocPot X}
    {s : X → X → ℂ} (hS : IsSection A L s) {x z : X} (hz : z ∈ L.U x) :
    s z z = 0 ↔ s x z = 0 := by
  have h := hS.2 x z z ⟨hz, L.mem_U z⟩
  have he1 := (Real.exp_pos (-L.φ x z)).ne'
  have he2 := (Real.exp_pos (-L.φ z z)).ne'
  constructor <;> intro h0
  · have h2 : ‖s x z‖ * Real.exp (-L.φ x z) = 0 := by rw [h, h0, norm_zero, zero_mul]
    rcases mul_eq_zero.1 h2 with h1 | h1
    · exact norm_eq_zero.1 h1
    · exact absurd h1 he1
  · have h2 : ‖s z z‖ * Real.exp (-L.φ z z) = 0 := by rw [← h, h0, norm_zero, zero_mul]
    rcases mul_eq_zero.1 h2 with h1 | h1
    · exact norm_eq_zero.1 h1
    · exact absurd h1 he2
end ReciprocityTheory.AnForm.P.LeviFormBoundaryTopology
