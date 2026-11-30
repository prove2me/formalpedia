-- Prove2me | Theorems.hex_46.hex_8a.Thm_Formalism_CohomologicalDescent_Symmetrization_swap_insertNth_eq_update
-- name    : Formalism.CohomologicalDescent.Symmetrization.swap_insertNth_eq_update
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T06:08:30.411087+00:00
-- url     : https://prove2.me/theorems/468a2250-be8c-59c6-b8a9-336cd1e77b4e
-- title:
--   Symmetrization: swap insert Nth eq update
-- statement:
--   The Symmetrization construction uses the swap insert Nth eq update property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/Symmetrization.lean#L670-L685
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/Symmetrization.lean#L670-L685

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
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.Symmetrization
variable (k : Type*) {R P M : Type*} [CommRing k] [AddCommGroup M] [Module k M] {n : ℕ}
variable [DecidableEq R] [DecidableEq P]

theorem Formalism.CohomologicalDescent.Symmetrization.swap_insertNth_eq_update (s : Fin (n + 1)) (t : Fin n) (v : R × P) (g : Fin n → R × P) :
    (fun x => (((s.insertNth v g : Fin (n + 1) → R × P) (Equiv.swap (s.succAbove t) s x)).1,
      ((s.insertNth v g : Fin (n + 1) → R × P) x).2)) =
      (s.insertNth ((g t).1, v.2) (Function.update g t (v.1, (g t).2)) : Fin (n + 1) → R × P) := by sorry
