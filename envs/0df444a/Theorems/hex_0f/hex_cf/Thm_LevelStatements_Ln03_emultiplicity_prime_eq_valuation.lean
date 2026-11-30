-- Prove2me | Theorems.hex_0f.hex_cf.Thm_LevelStatements_Ln03_emultiplicity_prime_eq_valuation
-- name    : LevelStatements.Ln03.emultiplicity_prime_eq_valuation
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T13:19:43.754741+00:00
-- url     : https://prove2.me/theorems/0fcf962d-dc6a-4285-8faa-ea07932166b5
-- title:
--   Ln03: emultiplicity prime eq valuation
-- statement:
--   The Ln03 construction uses the emultiplicity prime eq valuation property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/CyclotomicPowerSeries/EmultiplicityEqValuation.lean#L16-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/CyclotomicPowerSeries/EmultiplicityEqValuation.lean#L16-L21

import Mathlib
import Definitions.hex_22.hex_10.Def_Formalism_SharpRestriction_LevelLetterCocycles_CyclotomicPowerSeries_EmultiplicityEqValuation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open LevelStatements LevelStatements.Ln03
open Polynomial
variable {l : ℕ} [Fact l.Prime]

theorem LevelStatements.Ln03.emultiplicity_prime_eq_valuation (x : ℤ_[l]) (hx : x ≠ 0) :
    emultiplicity (l : ℤ_[l]) x = x.valuation := by sorry
