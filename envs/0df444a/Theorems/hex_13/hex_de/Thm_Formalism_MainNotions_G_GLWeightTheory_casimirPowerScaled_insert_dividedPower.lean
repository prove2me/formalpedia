-- Prove2me | Theorems.hex_13.hex_de.Thm_Formalism_MainNotions_G_GLWeightTheory_casimirPowerScaled_insert_dividedPower
-- name    : Formalism.MainNotions.G.GLWeightTheory.casimirPowerScaled_insert_dividedPower
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T19:37:38.753596+00:00
-- url     : https://prove2.me/theorems/13dedf63-c21a-5efc-9e89-51ffda2662a4
-- title:
--   GLWeight Theory: casimir Power Scaled insert divided Power
-- statement:
--   The GLWeight Theory construction uses the casimir Power Scaled insert divided Power property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/CasimirPowerScaledInsertDividedPower.lean#L86-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/CasimirPowerScaledInsertDividedPower.lean#L86-L98

import Definitions.hex_64.hex_46.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_DegreeZeroWeightsBounded
import Definitions.hex_5f.hex_27.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_CasimirPowerScaledInsertDividedPower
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
variable {n : ℕ} {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]

theorem Formalism.MainNotions.G.GLWeightTheory.casimirPowerScaled_insert_dividedPower {E : GLOps n K V} (hE : IsGLRep E) (c i : Fin n) (s : Finset (Fin n)) (his : i ∉ s)
    (hi : i ≠ c) (hs : ∀ j ∈ s, j ≠ c) (b q : ℕ) (y : V) :
    casimirPowerScaled E c (insert i s) b q y =
      ∑ k ∈ range (q + 1), (1 / (((q + b).choose k : ℕ) : K)) •
        divPowE E c i k (casimirPowerScaled E c s b (q - k) (divPowE E i c k y)) := by sorry
