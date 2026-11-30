-- Prove2me | Theorems.hex_05.hex_13.Thm_Formalism_MainNotions_LemmaBAlt_coeff_gl_action_diag
-- name    : Formalism.MainNotions.LemmaBAlt.coeff_gl_action_diag
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T20:23:00.842986+00:00
-- url     : https://prove2.me/theorems/05132263-7e34-5da0-ac5f-d1f20f88f513
-- title:
--   Lemma BAlt: coeff gl action diag
-- statement:
--   The Lemma BAlt construction uses the coeff gl action diag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/DividedPowerZeroOfGlActionZero.lean#L840-L849
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/DividedPowerZeroOfGlActionZero.lean#L840-L849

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

theorem Formalism.MainNotions.LemmaBAlt.coeff_gl_action_diag (S : Set (Fin N)) (a : Fin n) (m : Fin N × Fin n →₀ ℕ) (G : MvPolynomial (Fin N × Fin n) ℤ) :
    coeff m (glAct ℤ LL S a a G) = wtS LL S m a * coeff m G := by sorry
