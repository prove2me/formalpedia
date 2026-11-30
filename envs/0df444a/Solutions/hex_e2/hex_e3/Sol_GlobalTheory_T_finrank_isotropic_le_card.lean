-- Prove2me | solution 1 for GlobalTheory.T.finrank_isotropic_le_card
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T01:30:50.653557+00:00
-- url     : https://prove2.me/submissions/aa5784a6-0ec3-4db6-b007-c0a868017941

import Mathlib
import Definitions.hex_e6.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankIsotropicLeCard
import Mathlib
import Definitions.hex_dd.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankIsotropicLeCardStatement
import Theorems.hex_fc.hex_51.Thm_GlobalTheory_isotropic_finrank_le_card


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (K : Type) [Field K] (κ : Type) [Fintype κ] (L : Submodule K ((κ → K) × (κ → K))), (∀ a ∈ L, ∀ b ∈ L, a.1 ⬝ᵥ b.2 = b.1 ⬝ᵥ a.2) → Module.finrank K L ≤ Fintype.card κ := by
  first | exact @GlobalTheory.isotropic_finrank_le_card | exact GlobalTheory.isotropic_finrank_le_card | (intros; apply GlobalTheory.isotropic_finrank_le_card <;> assumption)
end _root_.GlobalTheory.T
