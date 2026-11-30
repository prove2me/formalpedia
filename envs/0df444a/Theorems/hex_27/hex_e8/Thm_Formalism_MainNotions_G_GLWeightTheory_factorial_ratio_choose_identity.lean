-- Prove2me | Theorems.hex_27.hex_e8.Thm_Formalism_MainNotions_G_GLWeightTheory_factorial_ratio_choose_identity
-- name    : Formalism.MainNotions.G.GLWeightTheory.factorial_ratio_choose_identity
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T19:40:55.862383+00:00
-- url     : https://prove2.me/theorems/27e8c4d3-0060-4e99-898c-d99cd1d39b1b
-- title:
--   GLWeight Theory: factorial ratio choose identity
-- statement:
--   The GLWeight Theory construction uses the factorial ratio choose identity property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/CasimirPowerScaledInsertDividedPower.lean#L72-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/CasimirPowerScaledInsertDividedPower.lean#L72-L84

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

theorem Formalism.MainNotions.G.GLWeightTheory.factorial_ratio_choose_identity (b q k : ℕ) (hk : k ≤ q) :
    ((b.factorial : K) / (((q + b).factorial : K) * (q.factorial : K))) * ((q.choose k : ℕ) : K) =
      (1 / (((q + b).choose k : ℕ) : K)) * ((k.factorial : K)⁻¹ *
        (((b.factorial : K) / (((q - k + b).factorial : K) * ((q - k).factorial : K))) * (k.factorial : K)⁻¹)) := by sorry
