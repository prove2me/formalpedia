-- Prove2me | Theorems.hex_45.hex_74.Thm_Formalism_CohomologicalDescent_Symmetrization_permSecond_mul_unitSecond
-- name    : Formalism.CohomologicalDescent.Symmetrization.permSecond_mul_unitSecond
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T16:32:00.762662+00:00
-- url     : https://prove2.me/theorems/4574197a-8eaa-55f1-957e-ddfabe838519
-- title:
--   Symmetrization: perm Second mul unit Second
-- statement:
--   The Symmetrization construction uses the perm Second mul unit Second property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/Symmetrization.lean#L359-L373
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/Symmetrization.lean#L359-L373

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

theorem Formalism.CohomologicalDescent.Symmetrization.permSecond_mul_unitSecond (σ : Equiv.Perm (Fin n)) (i : Fin n) (a b : R) :
    (permY k σ * unitY k i a b : Module.End k (Tens R P M n)) = unitY k (σ i) a b * permY k σ := by sorry
