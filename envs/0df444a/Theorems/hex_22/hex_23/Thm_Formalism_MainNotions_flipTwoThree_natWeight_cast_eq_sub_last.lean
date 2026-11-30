-- Prove2me | Theorems.hex_22.hex_23.Thm_Formalism_MainNotions_flipTwoThree_natWeight_cast_eq_sub_last
-- name    : Formalism.MainNotions.flipTwoThree.natWeight_cast_eq_sub_last
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T21:05:36.914557+00:00
-- url     : https://prove2.me/theorems/2223a7eb-1e0b-53c9-84b4-b9d3e5d439a7
-- title:
--   flip Two Three: nat Weight cast eq sub last
-- statement:
--   The flip Two Three construction uses the nat Weight cast eq sub last property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/SlopeMaxOpenOfHookTwoLeV.lean#L43-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/SlopeMaxOpenOfHookTwoLeV.lean#L43-L54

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

theorem Formalism.MainNotions.flipTwoThree.natWeight_cast_eq_sub_last {N : ℕ} (lam : DomWeight N) (hN : 0 < N) (i : Fin N) :
    ((lam.natW i : ℕ) : ℝ) = (lam.w i : ℝ) - (lam.w ⟨N - 1, by omega⟩ : ℝ) := by sorry
