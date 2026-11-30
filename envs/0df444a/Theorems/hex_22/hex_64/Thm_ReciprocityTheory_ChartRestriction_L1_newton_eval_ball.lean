-- Prove2me | Theorems.hex_22.hex_64.Thm_ReciprocityTheory_ChartRestriction_L1_newton_eval_ball
-- name    : ReciprocityTheory.ChartRestriction.L1.newton_eval_ball
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-24T21:35:51.663388+00:00
-- url     : https://prove2.me/theorems/226473cb-2e34-48a5-ba27-4fada651d53a
-- title:
--   L1: newton eval ball
-- statement:
--   The L1 construction uses the newton eval ball property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/UnramifiedIntegrals/KurNewton.lean#L40-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/UnramifiedIntegrals/KurNewton.lean#L40-L43

import Mathlib
import Definitions.hex_8b.hex_6f.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_KurDefs
import Definitions.hex_e1.hex_ac.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_KurNewton
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.L1
open Formalism.L2.Th1.CM
variable {K : Type} [NormedField K] [IsUltrametricDist K]

theorem ReciprocityTheory.ChartRestriction.L1.newton_eval_ball (Q : Polynomial (newtonBall K)) (a : newtonBall K) :
    (Q.map (newtonBall K).subtype).eval (a : K) = ((Q.eval a : newtonBall K) : K) := by sorry
