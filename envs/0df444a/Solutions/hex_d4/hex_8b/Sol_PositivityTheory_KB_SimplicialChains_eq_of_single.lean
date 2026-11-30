-- Prove2me | solution 1 for PositivityTheory.KB.SimplicialChains.eq_of_single
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T11:23:47.892621+00:00
-- url     : https://prove2.me/submissions/0ae127da-c164-4fae-9d96-94e87c0f5bb7

import Mathlib
import Definitions.hex_bf.hex_f4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_RationalSuccAbove_RatSuccAboveSucc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.SimplicialChains
namespace PositivityTheory.KB.SimplicialChains
theorem _root_.solution {α M : Type} [AddCommGroup M] [Module ℝ M] (φ ψ : (α →₀ ℝ) →ₗ[ℝ] M)
    (h : ∀ t, φ (Finsupp.single t 1) = ψ (Finsupp.single t 1)) (c : α →₀ ℝ) : φ c = ψ c := by
  have : φ = ψ := Finsupp.lhom_ext' fun t => LinearMap.ext_ring (by simpa using h t)
  rw [this]
end PositivityTheory.KB.SimplicialChains
