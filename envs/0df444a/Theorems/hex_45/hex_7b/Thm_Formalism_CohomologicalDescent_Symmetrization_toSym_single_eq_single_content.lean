-- Prove2me | Theorems.hex_45.hex_7b.Thm_Formalism_CohomologicalDescent_Symmetrization_toSym_single_eq_single_content
-- name    : Formalism.CohomologicalDescent.Symmetrization.toSym_single_eq_single_content
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T11:31:52.554063+00:00
-- url     : https://prove2.me/theorems/457bc99b-907b-5113-9747-70b46af019fe
-- title:
--   Symmetrization: to Sym single eq single content
-- statement:
--   The Symmetrization construction uses the to Sym single eq single content property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/Symmetrization.lean#L1494-L1508
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/Symmetrization.lean#L1494-L1508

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
variable {k R P M : Type*} [CommRing k] [AddCommGroup M] [Module k M] [DecidableEq R] [DecidableEq P] [Fintype R]
  [Fintype P] {n : ℕ}

theorem Formalism.CohomologicalDescent.Symmetrization.toSym_single_eq_single_content (g : Fin n → R × P) (u : M) :
    toSym k (Pi.single g u : Tens R P M n) = Pi.single (cont g) u := by sorry
