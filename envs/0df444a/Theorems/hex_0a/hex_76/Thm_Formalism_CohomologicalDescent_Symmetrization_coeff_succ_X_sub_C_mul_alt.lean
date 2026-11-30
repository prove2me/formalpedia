-- Prove2me | Theorems.hex_0a.hex_76.Thm_Formalism_CohomologicalDescent_Symmetrization_coeff_succ_X_sub_C_mul_alt
-- name    : Formalism.CohomologicalDescent.Symmetrization.coeff_succ_X_sub_C_mul_alt
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T06:15:32.843583+00:00
-- url     : https://prove2.me/theorems/0a76c8d2-e554-45cf-8960-c5f362d1ee32
-- title:
--   Symmetrization: coeff succ X sub C mul alt
-- statement:
--   The Symmetrization construction uses the coeff succ X sub C mul alt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/Symmetrization.lean#L1593-L1595
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/Symmetrization.lean#L1593-L1595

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

theorem Formalism.CohomologicalDescent.Symmetrization.coeff_succ_X_sub_C_mul_alt {A : Type*} [Ring A] (x0 : A) (q : A[X]) (a : ℕ) :
    ((X - C x0) * q).coeff (a + 1) = q.coeff a - x0 * q.coeff (a + 1) := by sorry
