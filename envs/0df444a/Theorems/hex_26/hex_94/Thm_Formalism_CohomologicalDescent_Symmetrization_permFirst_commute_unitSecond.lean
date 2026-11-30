-- Prove2me | Theorems.hex_26.hex_94.Thm_Formalism_CohomologicalDescent_Symmetrization_permFirst_commute_unitSecond
-- name    : Formalism.CohomologicalDescent.Symmetrization.permFirst_commute_unitSecond
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T11:32:29.111175+00:00
-- url     : https://prove2.me/theorems/26944914-3910-4d5c-a1bf-4df2d695965a
-- title:
--   Symmetrization: perm First commute unit Second
-- statement:
--   The Symmetrization construction uses the perm First commute unit Second property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/Symmetrization.lean#L340-L357
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/Symmetrization.lean#L340-L357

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

theorem Formalism.CohomologicalDescent.Symmetrization.permFirst_commute_unitSecond (σ : Equiv.Perm (Fin n)) (i : Fin n) (a b : R) :
    Commute (permX k σ : Module.End k (Tens R P M n)) (unitY k i a b) := by sorry
