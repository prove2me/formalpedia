-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LowerBoundFree_Line_mem_planeLine_3fda09898f5b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T09:04:42.373262+00:00
-- url     : https://prove2.me/submissions/4c1214bf-aeaf-4890-9e60-a312c8ee7e5d

import Mathlib
import Definitions.hex_a8.hex_3e.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_EqZeroOfIsIsoSub
import Definitions.hex_c8.hex_bb.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_CuspData

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open ReciprocityTheory.ChartRestriction.G.Geo
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {II : IntersectionSystem} {Ψ : Type} [Fintype Ψ] {Ω : Type} [Field Ω] [Algebra ℚ Ω]
  {E : Ψ → Type} [∀ τ, AddCommGroup (E τ)] [∀ τ, Module Ω (E τ)]
open GroundTheory.Heights₂.Heights.LowerBoundFree.Line
open GaussianInt
namespace GroundTheory.Heights₂.Heights.LowerBoundFree.Line
theorem _root_.solution {v : GaussianInt × GaussianInt} : v ∈ planeLine ↔ v.2 = 0 := by
  rw [planeLine, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩; simp
  · intro h; exact ⟨v.1, by ext <;> simp [h]⟩
end GroundTheory.Heights₂.Heights.LowerBoundFree.Line
