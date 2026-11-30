-- Prove2me | Theorems.hex_10.hex_43.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_FactorialSumBounds_sum_sub_eq_sum_Ioc
-- name    : Formalism.MainNotions.RamifiedCoefficientChains.S9.FactorialSumBounds.sum_sub_eq_sum_Ioc
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T10:39:39.145744+00:00
-- url     : https://prove2.me/theorems/10433eb3-b07c-4ce0-b654-1629307a548d
-- title:
--   Factorial Sum Bounds: sum sub eq sum Ioc
-- statement:
--   The Factorial Sum Bounds construction uses the sum sub eq sum Ioc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/SumSubEqSumIocOfSub.lean#L67-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/SumSubEqSumIocOfSub.lean#L67-L87

import Mathlib
import Definitions.hex_88.hex_70.Def_Formalism_SharpRestriction_LevelLetterCocycles_SumSubEqSumIocOfSub
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.RamifiedCoefficientChains Formalism.MainNotions.RamifiedCoefficientChains.S9 Formalism.MainNotions.RamifiedCoefficientChains.S9.FactorialSumBounds
open Finset
variable (l : ℕ) [hl : Fact l.Prime]

theorem Formalism.MainNotions.RamifiedCoefficientChains.S9.FactorialSumBounds.sum_sub_eq_sum_Ioc (j0 : ℤ) (k0 k1 : ℕ) (T : Finset ℤ)
    (hT : ∀ j, j ∈ T ↔ (k0 : ℤ) < j0 - j ∧ j0 - j ≤ k1) :
    ∑ j ∈ T, padicValInt l (j0 - j) = ∑ m ∈ Ioc k0 k1, padicValNat l m := by sorry
