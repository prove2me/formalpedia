-- Prove2me | Theorems.hex_39.hex_72.Thm_Formalism_CohomologicalDescent_Symmetrization_weight_content_update
-- name    : Formalism.CohomologicalDescent.Symmetrization.weight_content_update
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T16:32:05.33304+00:00
-- url     : https://prove2.me/theorems/3972856f-d871-5fbb-a50e-a1af713b6291
-- title:
--   Symmetrization: weight content update
-- statement:
--   The Symmetrization construction uses the weight content update property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/Symmetrization.lean#L1795-L1807
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/Symmetrization.lean#L1795-L1807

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

theorem Formalism.CohomologicalDescent.Symmetrization.weight_content_update {n : ℕ} (g : Fin n → R × P) (j : Fin n) (b' : R) :
    beta (cont (Function.update g j (b', (g j).2))) + Pi.single (Sum.inr b') 1 - Pi.single (Sum.inr (g j).1) 1 =
      beta (cont g) := by sorry
