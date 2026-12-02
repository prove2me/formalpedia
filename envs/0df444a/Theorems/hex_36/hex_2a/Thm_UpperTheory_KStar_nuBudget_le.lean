-- Prove2me | Theorems.hex_36.hex_2a.Thm_UpperTheory_KStar_nuBudget_le
-- name    : UpperTheory.KStar.nuBudget_le
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T06:10:26.078229+00:00
-- url     : https://prove2.me/theorems/362a6496-8f88-5e93-88ad-e5a82b02df37
-- title:
--   KStar: nu Budget le
-- statement:
--   The KStar construction uses the nu Budget le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/CyclotomicOrders/NuHost.lean#L41-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/CyclotomicOrders/NuHost.lean#L41-L42

import Mathlib
import Definitions.hex_31.hex_f0.Def_Formalism_SharpRestriction_LevelLetterCocycles_BlochKatoPhases
import Definitions.hex_ba.hex_50.Def_Development_AutomorphicArithmetic_ResidueCharacters_TwistedPlaces
import Definitions.hex_66.hex_8b.Def_Development_AutomorphicArithmetic_CyclotomicBounds_RootsOfUnity_NuRecord
import Definitions.hex_b0.hex_23.Def_Development_AutomorphicArithmetic_CyclotomicBounds_CyclotomicOrders_NuHost
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions
open UpperTheory UpperTheory.KStar

theorem UpperTheory.KStar.nuBudget_le (D : D7) : nuBudget D ≤ 2 * Real.log D.R.n + Real.log D.R.t + Real.log D.R.r := by sorry
