-- Prove2me | Theorems.hex_22.hex_03.Thm_Formalism_MainNotions_Inhab_exists_odd
-- name    : Formalism.MainNotions.Inhab.exists_odd
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T15:47:26.03904+00:00
-- url     : https://prove2.me/theorems/2203bde5-4a4b-58bc-8a41-844b8174fbe8
-- title:
--   Inhab: exists odd
-- statement:
--   The Inhab construction uses the exists odd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/InertJacobiLevels/SizeDataAt.lean#L169-L176
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/InertJacobiLevels/SizeDataAt.lean#L169-L176

import Definitions.hex_d5.hex_7d.Def_Formalism_SharpRestriction_InertJacobiLevels_RayPrimes
import Definitions.hex_1a.hex_c9.Def_Formalism_SharpRestriction_InertJacobiLevels_SizeDataAt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Inhab
open Formalism.BasicNotions Formalism.FrobeniusOrbits Formalism.TwoAdicCyclotomicDecomposition NumberField

theorem Formalism.MainNotions.Inhab.exists_odd (L : ℝ) (hL : 20 < L) : ∃ s : ℕ, L ≤ ((2 * s + 15 : ℕ) : ℝ) ∧ ((2 * s + 15 : ℕ) : ℝ) < L + 2 := by sorry
