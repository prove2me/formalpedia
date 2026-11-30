-- Prove2me | Theorems.hex_39.hex_b6.Thm_Formalism_MainNotions_G_GLWeightTheory_mem_bounded_degree_exponents_iff
-- name    : Formalism.MainNotions.G.GLWeightTheory.mem_bounded_degree_exponents_iff
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T06:41:55.424172+00:00
-- url     : https://prove2.me/theorems/39b67257-fec3-49e1-83e3-16ba2564cbed
-- title:
--   GLWeight Theory: mem bounded degree exponents iff
-- statement:
--   The GLWeight Theory construction uses the mem bounded degree exponents iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/MemBoundedDegreeExponentsIff.lean#L57-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/MemBoundedDegreeExponentsIff.lean#L57-L67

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

theorem Formalism.MainNotions.G.GLWeightTheory.mem_bounded_degree_exponents_iff {σ : Type*} [Fintype σ] {c : ℕ} {j : σ → ℕ} : j ∈ boundedDegreeExponents σ c ↔ ∑ k, j k ≤ 4 * c := by sorry
