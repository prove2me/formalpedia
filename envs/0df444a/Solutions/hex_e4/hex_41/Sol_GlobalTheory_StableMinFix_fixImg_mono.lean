-- Prove2me | solution 1 for GlobalTheory.StableMinFix.fixImg_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T09:55:51.982805+00:00
-- url     : https://prove2.me/submissions/a4a224db-6a9b-4bb0-a503-e4be57014f45

import Mathlib
import Definitions.hex_c8.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeSocleOverOfSimple
import Definitions.hex_96.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianInvariantFormOrthogonalSplit

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Topology
noncomputable section
open GlobalTheory GlobalTheory.StableMinFix
variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
namespace GlobalTheory.StableMinFix
theorem _root_.solution (ρ : G →* Module.End ℂ V) (B : V → V → ℂ) (K₀ : Subgroup G) (s : Finset V)
    {Z₁ Z : Submodule ℂ V} (h : Z₁ ≤ Z) : fixImg ρ B K₀ s Z₁ ≤ fixImg ρ B K₀ s Z :=
  Submodule.span_mono (Set.image_mono fun _ hz => ⟨h hz.1, hz.2⟩)
end GlobalTheory.StableMinFix
