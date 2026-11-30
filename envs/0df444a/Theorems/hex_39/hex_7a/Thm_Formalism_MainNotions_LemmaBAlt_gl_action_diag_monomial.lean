-- Prove2me | Theorems.hex_39.hex_7a.Thm_Formalism_MainNotions_LemmaBAlt_gl_action_diag_monomial
-- name    : Formalism.MainNotions.LemmaBAlt.gl_action_diag_monomial
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T20:22:44.548428+00:00
-- url     : https://prove2.me/theorems/397a5dfc-cf11-50a3-8ce0-d1a2806accb6
-- title:
--   Lemma BAlt: gl action diag monomial
-- statement:
--   The Lemma BAlt construction uses the gl action diag monomial property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/DividedPowerZeroOfGlActionZero.lean#L830-L838
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/DividedPowerZeroOfGlActionZero.lean#L830-L838

import Definitions.hex_7e.hex_61.Def_Formalism_SharpRestriction_GrowthBounds_StatementOfDegreeAndBound
import Definitions.hex_f2.hex_c4.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_DividedPowerZeroOfGlActionZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
open Formalism Formalism.MainNotions Formalism.MainNotions.LemmaBAlt
variable {N n : ℕ} (LL : Letters (Fin N))

theorem Formalism.MainNotions.LemmaBAlt.gl_action_diag_monomial (S : Set (Fin N)) (a : Fin n) (m : Fin N × Fin n →₀ ℕ) (c : ℤ) :
    glAct ℤ LL S a a (monomial m c) = monomial m (wtS LL S m a * c) := by sorry
