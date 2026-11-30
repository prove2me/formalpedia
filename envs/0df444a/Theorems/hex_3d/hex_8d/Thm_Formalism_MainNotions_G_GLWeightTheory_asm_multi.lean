-- Prove2me | Theorems.hex_3d.hex_8d.Thm_Formalism_MainNotions_G_GLWeightTheory_asm_multi
-- name    : Formalism.MainNotions.G.GLWeightTheory.asm_multi
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T06:45:58.298318+00:00
-- url     : https://prove2.me/theorems/3d8de666-1275-4785-ba49-1ec834bb4b84
-- title:
--   GLWeight Theory: asm multi
-- statement:
--   The GLWeight Theory construction uses the asm multi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/MemBoundedDegreeExponentsIff.lean#L79-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/MemBoundedDegreeExponentsIff.lean#L79-L118

import Definitions.hex_a9.hex_9b.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_PadicGeMulNat
import Definitions.hex_1a.hex_a3.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_MemBoundedDegreeExponentsIff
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

theorem Formalism.MainNotions.G.GLWeightTheory.asm_multi {p : ℕ} [Fact p.Prime] {σ : Type*} [Fintype σ] (f : σ → ℕ → ℚ)
    (hf : ∀ k, Dec p (1 / 4) 0 (f k)) (c : ℕ) (x : σ → ℕ) :
    PadicGe p (∏ k, f k (x k) -
      ∑ j ∈ boundedDegreeExponents σ c, (∏ k, mah (f k) (j k)) * ∏ k, ((x k).choose (j k) : ℚ)) c := by sorry
