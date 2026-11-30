-- Prove2me | Theorems.hex_38.hex_e0.Thm_Formalism_MainNotions_G_GLWeightTheory_singleConjugation_commute
-- name    : Formalism.MainNotions.G.GLWeightTheory.singleConjugation_commute
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T19:42:09.994403+00:00
-- url     : https://prove2.me/theorems/38e0a2d3-00b6-430e-a555-a6fdb0f022ca
-- title:
--   GLWeight Theory: single Conjugation commute
-- statement:
--   The GLWeight Theory construction uses the single Conjugation commute property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/CasimirPowerScaledInsertDividedPower.lean#L32-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/CasimirPowerScaledInsertDividedPower.lean#L32-L45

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

theorem Formalism.MainNotions.G.GLWeightTheory.singleConjugation_commute {E : GLOps n K V} (hE : IsGLRep E) (c i j : Fin n) (hi : i ≠ c) (hj : j ≠ c) :
    Commute (singleConjugation E c i) (singleConjugation E c j) := by sorry
