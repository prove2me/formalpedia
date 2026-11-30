-- Prove2me | Theorems.hex_11.hex_62.Thm_Formalism_CohomologicalDescent_Symmetrization_permSecond_mul_positionCasimir
-- name    : Formalism.CohomologicalDescent.Symmetrization.permSecond_mul_positionCasimir
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T16:33:45.353595+00:00
-- url     : https://prove2.me/theorems/1162b242-a3ba-4e52-a3b5-563fb8add5d1
-- title:
--   Symmetrization: perm Second mul position Casimir
-- statement:
--   The Symmetrization construction uses the perm Second mul position Casimir property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/Symmetrization.lean#L482-L486
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/Symmetrization.lean#L482-L486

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

theorem Formalism.CohomologicalDescent.Symmetrization.permSecond_mul_positionCasimir (EM : R → R → Module.End k M) (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    (permY k σ * Om k EM i : Module.End k (Tens R P M n)) = Om k EM (σ i) * permY k σ := by sorry
