-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.N2.Size.JSet_card
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T20:20:24.911643+00:00
-- url     : https://prove2.me/submissions/e9f237df-614b-4d81-b78b-07dcd2f8344e

import Definitions.hex_e2.hex_3d.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_StatementTop
import Definitions.hex_c8.hex_7d.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_ExtensionCocycleProofs_SizeBoundSecondCase
import Theorems.hex_7f.hex_a6.Thm_Formalism_RepresentationBoundsCohomology_N2_Size_JSet_subset

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.N2 Formalism.RepresentationBoundsCohomology.N2.Size
open Finset
namespace Formalism.RepresentationBoundsCohomology.N2.Size
theorem _root_.solution (M h : ℕ) (jumps : Finset ℤ) (hj : ∀ a ∈ jumps, -(M : ℤ) ≤ a ∧ a ≤ h) :
    (JSet jumps M).card ≤ h + 2 * M := by
  calc (JSet jumps M).card ≤ (Icc (1 - (M : ℤ)) ((h : ℤ) + M)).card :=
        Finset.card_le_card (JSet_subset M h jumps hj)
    _ = h + 2 * M := by
        rw [Int.card_Icc]
        omega
end Formalism.RepresentationBoundsCohomology.N2.Size
