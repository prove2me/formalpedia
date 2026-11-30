-- Prove2me | Theorems.hex_32.hex_13.Thm_Formalism_CohomologicalDescent_LP_lpc_form_unitY
-- name    : Formalism.CohomologicalDescent.LP.lpc_form_unitY
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T16:31:14.849852+00:00
-- url     : https://prove2.me/theorems/3213ebfc-0fac-5169-9ac7-c9250f857217
-- title:
--   LP: lpc form unit Y
-- statement:
--   The LP construction uses the lpc form unit Y property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/LpcDpartCommEps.lean#L167-L201
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/LpcDpartCommEps.lean#L167-L201

import Definitions.hex_44.hex_46.Def_Formalism_PieriBlockIdeals_StatementLP
import Definitions.hex_f0.hex_bc.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_BinaryFormsExample
import Definitions.hex_a1.hex_6b.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_LpcDpartCommEps
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.LP
open Formalism.CohomologicalDescent.Symmetrization Formalism.CohomologicalDescent.BinaryFormsExample
variable {K R P M : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [AddCommGroup M] [Module K M]
  [Fintype R] [Fintype P] [DecidableEq R] [DecidableEq P] {n : ℕ}

theorem Formalism.CohomologicalDescent.LP.lpc_form_unitY (B : LinearMap.BilinForm K M) (s : Fin n) (a b : R) (x y : Tens R P M n) :
    tensForm n B (unitY K s a b x) y = tensForm n B x (unitY K s b a y) := by sorry
