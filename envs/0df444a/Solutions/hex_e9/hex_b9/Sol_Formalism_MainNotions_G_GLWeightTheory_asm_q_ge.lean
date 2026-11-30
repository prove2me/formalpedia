-- Prove2me | solution 1 for Formalism.MainNotions.G.GLWeightTheory.asm_q_ge
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T20:39:07.824656+00:00
-- url     : https://prove2.me/submissions/34724868-2cd0-4cb5-8774-a0acbfda880e

import Definitions.hex_a9.hex_9b.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_PadicGeMulNat
import Definitions.hex_1a.hex_a3.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_MemBoundedDegreeExponentsIff
import Theorems.hex_bf.hex_00.Thm_Formalism_MainNotions_G_GLWeightTheory_asm_padicGe_prod
import Theorems.hex_8f.hex_66.Thm_Formalism_MainNotions_G_GLWeightTheory_padicGe_mono


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
namespace Formalism.MainNotions.G.GLWeightTheory
theorem _root_.solution {p : ℕ} [Fact p.Prime] {σ : Type*} [Fintype σ] (f : σ → ℕ → ℚ)
    (hf : ∀ k, Dec p (1 / 4) 0 (f k)) (j : σ → ℕ) :
    PadicGe p (∏ k, mah (f k) (j k)) (((∑ k, j k : ℕ) : ℝ) / 4) := by
  have h := asm_padicGe_prod Finset.univ (fun k => mah (f k) (j k))
    (fun k => (1 / 4 : ℝ) * (j k : ℝ) + 0) (fun k _ => hf k (j k))
  refine padicGe_mono h (le_of_eq ?_)
  push_cast
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun k _ => by ring
end Formalism.MainNotions.G.GLWeightTheory
