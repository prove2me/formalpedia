-- Prove2me | Theorems.hex_2e.hex_cf.Thm_Formalism_MainNotions_G_GLWeightTheory_casimirConjugation_eq_sum_single
-- name    : Formalism.MainNotions.G.GLWeightTheory.casimirConjugation_eq_sum_single
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T19:41:34.319474+00:00
-- url     : https://prove2.me/theorems/2ecfc185-8366-44e6-ac8b-274c9118de2a
-- title:
--   GLWeight Theory: casimir Conjugation eq sum single
-- statement:
--   The GLWeight Theory construction uses the casimir Conjugation eq sum single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/CasimirPowerScaledInsertDividedPower.lean#L29-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/CasimirPowerScaledInsertDividedPower.lean#L29-L30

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
variable {n : ℕ} {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem Formalism.MainNotions.G.GLWeightTheory.casimirConjugation_eq_sum_single (E : GLOps n K V) (c : Fin n) (s : Finset (Fin n)) :
    casimirConjugation E c s = ∑ i ∈ s, singleConjugation E c i := by sorry
