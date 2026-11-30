-- Prove2me | Theorems.hex_0e.hex_de.Thm_Formalism_MainNotions_flipTwoThree_sum_natWeight_eq_colAbsShifted
-- name    : Formalism.MainNotions.flipTwoThree.sum_natWeight_eq_colAbsShifted
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T07:04:43.625386+00:00
-- url     : https://prove2.me/theorems/0ededecc-f421-4146-bccf-a7415d259852
-- title:
--   flip Two Three: sum nat Weight eq col Abs Shifted
-- statement:
--   The flip Two Three construction uses the sum nat Weight eq col Abs Shifted property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/SlopeMaxOpenOfHookTwoLeV.lean#L84-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/SlopeMaxOpenOfHookTwoLeV.lean#L84-L89

import Definitions.hex_76.hex_06.Def_Formalism_SharpRestriction_GlobalSchurBounds_IntegrableOfContinuousCircleMeasure
import Definitions.hex_af.hex_81.Def_Formalism_GradedWeylDivisibility_StatementB
import Definitions.hex_f2.hex_29.Def_Formalism_SharpRestriction_GlobalSchurBounds_SlopeMaxOpenOfHookTwoLeV
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipTwoThree
open Formalism.BasicNotions NumberField

theorem Formalism.MainNotions.flipTwoThree.sum_natWeight_eq_colAbsShifted (D : D7) (u : D.what₂.Word) (τ : D.what₂.Tau) :
    (∑ l : Fin (D.R.N 0), (((((D.fm u).lam 0 τ).natW l : ℕ)) : ℝ)) = colAbsP D u τ := by sorry
