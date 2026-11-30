-- Prove2me | Theorems.hex_14.hex_03.Thm_Formalism_MainNotions_G_GLWeightTheory_binomial_diagonal_apply_weight
-- name    : Formalism.MainNotions.G.GLWeightTheory.binomial_diagonal_apply_weight
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T09:17:21.893527+00:00
-- url     : https://prove2.me/theorems/14032808-d3a6-48c8-ba50-2b2848959f06
-- title:
--   GLWeight Theory: binomial diagonal apply weight
-- statement:
--   The GLWeight Theory construction uses the binomial diagonal apply weight property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/MemWeightSpaceIffDiagonalEigen.lean#L66-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/MemWeightSpaceIffDiagonalEigen.lean#L66-L79

import Definitions.hex_43.hex_3b.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_NontrivialIsotypicWeightZeroKilled
import Definitions.hex_6b.hex_84.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_MemWeightSpaceIffDiagonalEigen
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
variable {n : ℕ} {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem Formalism.MainNotions.G.GLWeightTheory.binomial_diagonal_apply_weight [CharZero K] (E : GLOps n K V) (a : Fin n) (ν : Fin n → ℤ) (x : V)
    (hx : x ∈ weightSp E ν) (k : ℕ) :
    binomE E a k x = ((Ring.choose (ν a) k : ℤ) : K) • x := by sorry
