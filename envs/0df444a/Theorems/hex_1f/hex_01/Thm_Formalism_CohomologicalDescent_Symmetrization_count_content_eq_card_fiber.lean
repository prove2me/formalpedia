-- Prove2me | Theorems.hex_1f.hex_01.Thm_Formalism_CohomologicalDescent_Symmetrization_count_content_eq_card_fiber
-- name    : Formalism.CohomologicalDescent.Symmetrization.count_content_eq_card_fiber
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T11:32:22.716829+00:00
-- url     : https://prove2.me/theorems/1f01f636-39b0-525b-b91d-964be0253c54
-- title:
--   Symmetrization: count content eq card fiber
-- statement:
--   The Symmetrization construction uses the count content eq card fiber property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/Symmetrization.lean#L1401-L1406
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/Symmetrization.lean#L1401-L1406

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
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.Symmetrization
variable {ι : Type*} {n : ℕ}
variable [DecidableEq ι]

theorem Formalism.CohomologicalDescent.Symmetrization.count_content_eq_card_fiber (g : Fin n → ι) (v : ι) :
    Multiset.count v (cont g).1 = Fintype.card {a // g a = v} := by sorry
