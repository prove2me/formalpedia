-- Prove2me | solution 1 for GlobalTheory.T.coboundary_of_padicAlgCl_uniform_approx
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T01:31:39.684508+00:00
-- url     : https://prove2.me/submissions/1195ca89-9533-411b-9f16-38e7e6cdd97c

import Mathlib
import Definitions.hex_ef.hex_61.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CoboundaryOfPadicAlgClUniformApprox
import Mathlib
import Definitions.hex_73.hex_06.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CoboundaryOfPadicAlgClUniformApproxStatement
import Theorems.hex_2e.hex_57.Thm_GlobalTheory_UniformCoboundary_coboundary_of_padic_approx


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (Γ : Type) (S : Set Γ) (M : Γ → Matrix (Fin 2) (Fin 2) (PadicAlgCl l)) (f : ℕ → Γ → Fin 2 → PadicAlgCl l) (y : Γ → Fin 2 → PadicAlgCl l), (∀ s i j, ‖M s i j‖ ≤ 1) → (∀ r, ∃ v : Fin 2 → PadicAlgCl l, ∀ s ∈ S, f r s = M s *ᵥ v - v) → (∀ r s i, ‖y s i - f r s i‖ ≤ ‖((l : ℕ) : PadicAlgCl l) ^ r‖) → ∃ v : Fin 2 → PadicAlgCl l, ∀ s ∈ S, y s = M s *ᵥ v - v := by
  first | exact @GlobalTheory.UniformCoboundary.coboundary_of_padic_approx | exact GlobalTheory.UniformCoboundary.coboundary_of_padic_approx | (intros; apply GlobalTheory.UniformCoboundary.coboundary_of_padic_approx <;> assumption)
end _root_.GlobalTheory.T
