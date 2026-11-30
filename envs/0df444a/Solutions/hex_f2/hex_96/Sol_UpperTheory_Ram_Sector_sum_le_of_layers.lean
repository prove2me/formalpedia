-- Prove2me | solution 1 for UpperTheory.Ram.Sector.sum_le_of_layers
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T02:30:33.12107+00:00
-- url     : https://prove2.me/submissions/6ef09db7-24e8-4a89-ba8d-8f421f234425

import Mathlib
import Definitions.hex_30.hex_14.Def_Development_AutomorphicArithmetic_CyclotomicBounds_RamifiedDiscriminants_Sector

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Complex
open UpperTheory UpperTheory.Ram UpperTheory.Ram.Sector
open MeasureTheory
namespace UpperTheory.Ram.Sector
theorem _root_.solution {X J : Type*} [MeasurableSpace X] (μ : Measure X) (T : J → Set X) (s : X → ℕ) (w : ℕ)
    (hw : ∀ x, s x < w) (J0 : Finset J) (M : ENNReal)
    (h : ∀ k, ∑ j ∈ J0, μ (T j ∩ {x | s x = k}) ≤ M) : ∑ j ∈ J0, μ (T j) ≤ w * M := by
  have h1 : ∀ j, μ (T j) ≤ ∑ k ∈ Finset.range w, μ (T j ∩ {x | s x = k}) := fun j => by
    refine le_trans (measure_mono ?_) (measure_biUnion_finset_le _ _)
    intro x hx
    exact Set.mem_biUnion (Finset.mem_coe.2 (Finset.mem_range.2 (hw x))) ⟨hx, rfl⟩
  calc ∑ j ∈ J0, μ (T j) ≤ ∑ j ∈ J0, ∑ k ∈ Finset.range w, μ (T j ∩ {x | s x = k}) := Finset.sum_le_sum fun j _ => h1 j
    _ = ∑ k ∈ Finset.range w, ∑ j ∈ J0, μ (T j ∩ {x | s x = k}) := Finset.sum_comm
    _ ≤ ∑ _k ∈ Finset.range w, M := Finset.sum_le_sum fun k _ => h k
    _ = w * M := by simp
end UpperTheory.Ram.Sector
