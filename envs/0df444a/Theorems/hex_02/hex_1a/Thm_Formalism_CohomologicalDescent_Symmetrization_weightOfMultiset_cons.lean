-- Prove2me | Theorems.hex_02.hex_1a.Thm_Formalism_CohomologicalDescent_Symmetrization_weightOfMultiset_cons
-- name    : Formalism.CohomologicalDescent.Symmetrization.weightOfMultiset_cons
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T11:31:51.759061+00:00
-- url     : https://prove2.me/theorems/021ad391-64a9-5182-8ca3-ab71039aa3dc
-- title:
--   Symmetrization: weight Of Multiset cons
-- statement:
--   The Symmetrization construction uses the weight Of Multiset cons property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/Symmetrization.lean#L1770-L1783
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/Symmetrization.lean#L1770-L1783

import Definitions.hex_27.hex_7d.Def_Formalism_PieriBlockIdeals_IntegralQuotient
import Definitions.hex_f7.hex_99.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_InnerProductFormulaField
import Definitions.hex_ef.hex_1b.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_Symmetrization
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open Polynomial
open Polynomial
open Polynomial
open Polynomial
open Polynomial
open Polynomial
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.Symmetrization
variable {R P : Type*} [DecidableEq R] [DecidableEq P]

theorem Formalism.CohomologicalDescent.Symmetrization.weightOfMultiset_cons (v : R × P) (s : Multiset (R × P)) :
    weightOfMultiset (v ::ₘ s) = letterRoot v + weightOfMultiset s := by sorry
