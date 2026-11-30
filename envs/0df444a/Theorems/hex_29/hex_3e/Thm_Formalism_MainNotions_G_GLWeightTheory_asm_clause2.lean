-- Prove2me | Theorems.hex_29.hex_3e.Thm_Formalism_MainNotions_G_GLWeightTheory_asm_clause2
-- name    : Formalism.MainNotions.G.GLWeightTheory.asm_clause2
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T19:36:57.721131+00:00
-- url     : https://prove2.me/theorems/293e65f8-acc1-574e-a704-87d5aa02c9f8
-- title:
--   GLWeight Theory: asm clause2
-- statement:
--   The GLWeight Theory construction uses the asm clause2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/MemBoundedDegreeExponentsIff.lean#L161-L175
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/MemBoundedDegreeExponentsIff.lean#L161-L175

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

theorem Formalism.MainNotions.G.GLWeightTheory.asm_clause2 (p : ℕ) [Fact p.Prime] (f : ℕ → ℚ) (a : ℕ → ℚ)
    (h1 : ∀ m : ℕ, f m = ∑ j ∈ Finset.range (m + 1), a j * (m.choose j : ℚ))
    (h2 : ∀ j : ℕ, PadicGe p (a j) ((j : ℝ) / 4)) (c : ℕ) :
    ∃ q : ℕ → ℚ, (∀ j, PadicGe p (q j) 0) ∧
        ∀ m : ℕ, PadicGe p (f m - ∑ j ∈ Finset.range (4 * c + 1), q j * (m.choose j : ℚ)) c := by sorry
