-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PRep.CIndKer.dc_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T07:29:00.874132+00:00
-- url     : https://prove2.me/submissions/2f772e93-2fbf-4bd8-a8a1-bc3f2c8647fc

import Mathlib
import Definitions.hex_cf.hex_27.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsOpenFixedOfSubgroup
import Definitions.hex_89.hex_96.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsFiniteSupport
import Definitions.hex_56.hex_be.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompactInductionTwistedKernel

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep Topology
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PRep GlobalTheory.CompanionTheory.PRep.CIndKer
variable {G W : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [AddCommGroup W] [Module ℂ W]
namespace GlobalTheory.CompanionTheory.PRep.CIndKer
theorem _root_.solution (H K : Subgroup G) (c : G) : ∀ h ∈ H, ∀ g, h * g ∈ dc H K c ↔ g ∈ dc H K c := by
  intro h hh g
  constructor
  · rintro ⟨b, k, hk, e⟩
    refine ⟨⟨h, hh⟩⁻¹ * b, k, hk, ?_⟩
    have : g = h⁻¹ * (h * g) := by group
    rw [this, e]
    push_cast
    group
  · rintro ⟨b, k, hk, rfl⟩
    exact ⟨⟨h, hh⟩ * b, k, hk, by push_cast; group⟩
end GlobalTheory.CompanionTheory.PRep.CIndKer
