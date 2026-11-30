-- Prove2me | Theorems.hex_19.hex_b1.Thm_Formalism_CohomologicalDescent_Symmetrization_commute_positionGenerator_of_commute
-- name    : Formalism.CohomologicalDescent.Symmetrization.commute_positionGenerator_of_commute
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T16:34:01.520162+00:00
-- url     : https://prove2.me/theorems/19b14d50-7bc8-5a29-96c3-ea8f2b5f7bd5
-- title:
--   Symmetrization: commute position Generator of commute
-- statement:
--   The Symmetrization construction uses the commute position Generator of commute property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/Symmetrization.lean#L464-L472
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/Symmetrization.lean#L464-L472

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
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.Symmetrization
variable (k : Type*) {R P M : Type*} [CommRing k] [AddCommGroup M] [Module k M] {n : ℕ}
variable [DecidableEq R] [DecidableEq P]
variable [Fintype R]

theorem Formalism.CohomologicalDescent.Symmetrization.commute_positionGenerator_of_commute (EM : R → R → Module.End k M) (T : Module.End k (Tens R P M n))
    (h0 : ∀ a b, Commute T (onM k (EM a b))) (h1 : ∀ j a b, Commute T (unitY k j a b)) :
    ∀ a b c, Commute T (factorGenerator k EM n a b c)
  := by sorry
