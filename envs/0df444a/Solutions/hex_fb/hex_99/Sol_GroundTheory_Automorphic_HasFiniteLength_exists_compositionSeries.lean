-- Prove2me | solution 1 for GroundTheory.Automorphic.HasFiniteLength.exists_compositionSeries
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T11:27:17.993394+00:00
-- url     : https://prove2.me/submissions/b773c894-ee45-4753-a018-18eeff260635

import Mathlib
import Definitions.hex_dc.hex_d3.Def_GroundTheory_AutomorphicForms_FiniteLengthJacquet
import Definitions.hex_83.hex_13.Def_GroundTheory_AutomorphicForms_FiniteLengthPieces
import Definitions.hex_6c.hex_ff.Def_GroundTheory_AutomorphicForms_FiniteLengthSeries
import Theorems.hex_0e.hex_31.Thm_GroundTheory_Automorphic_HasFiniteLength_wellFoundedGT
import Theorems.hex_23.hex_00.Thm_GroundTheory_Automorphic_HasFiniteLength_wellFoundedLT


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
open GroundTheory GroundTheory.Automorphic
open Function Parabolic
universe u
variable {G : Type*} [Group G] {V : Type*} [AddCommGroup V] [Module ℂ V]
  {ρ : Representation ℂ G V}
namespace GroundTheory.Automorphic
namespace HasFiniteLength
theorem _root_.solution (h : HasFiniteLength ρ) :
    ∃ (k : ℕ) (S : ℕ → Subrepresentation ρ), S 0 = ⊥ ∧ S k = ⊤ ∧ ∀ j < k, S j ⋖ S (j + 1) := by
  have := h.wellFoundedLT
  have := h.wellFoundedGT
  obtain ⟨a, h0, k, hk, hcov⟩ :=
    exists_covBy_seq_of_wellFoundedLT_wellFoundedGT_of_le (bot_le : (⊥ : Subrepresentation ρ) ≤ ⊤)
  exact ⟨k, a, h0, hk, hcov⟩
end HasFiniteLength
end GroundTheory.Automorphic
