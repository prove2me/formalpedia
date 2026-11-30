-- Prove2me | Theorems.hex_2b.hex_89.Thm_Formalism_CohomologicalDescent_Symmetrization_jucysMurphyProduct_expand_coeff
-- name    : Formalism.CohomologicalDescent.Symmetrization.jucysMurphyProduct_expand_coeff
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T16:37:14.946605+00:00
-- url     : https://prove2.me/theorems/2b8980ba-fd19-5fd3-8e3c-91098fe6538e
-- title:
--   Symmetrization: jucys Murphy Product expand coeff
-- statement:
--   The Symmetrization construction uses the jucys Murphy Product expand coeff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/Symmetrization.lean#L1650-L1663
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/Symmetrization.lean#L1650-L1663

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
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.Symmetrization
variable {K R P M : Type*} [CommRing K] [AddCommGroup M] [Module K M] [DecidableEq R] [DecidableEq P] [Fintype R]
  {n : ℕ}

theorem Formalism.CohomologicalDescent.Symmetrization.jucysMurphyProduct_expand_coeff (EM : R → R → Module.End K M) (t : K) :
    (AA K EM n t : Module.End K (Tens R P M n)) =
      t ^ n • (1 : Module.End K (Tens R P M n)) + ∑ a : Fin n, t ^ a.val • (AApoly K EM n).coeff a.val := by sorry
