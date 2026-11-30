-- Prove2me | Theorems.hex_26.hex_8e.Thm_Formalism_CohomologicalDescent_Symmetrization_norm_apply_eq_mfact_smul
-- name    : Formalism.CohomologicalDescent.Symmetrization.norm_apply_eq_mfact_smul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T11:32:16.39191+00:00
-- url     : https://prove2.me/theorems/268e6dfd-adcc-5b95-981c-f9b523966429
-- title:
--   Symmetrization: norm apply eq mfact smul
-- statement:
--   The Symmetrization construction uses the norm apply eq mfact smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/Symmetrization.lean#L1452-L1455
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/Symmetrization.lean#L1452-L1455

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

theorem Formalism.CohomologicalDescent.Symmetrization.norm_apply_eq_mfact_smul (y : Sym (R × P) n → M) (g : Fin n → R × P) :
    NmS k y g = mfact (cont g) • y (cont g) := by sorry
