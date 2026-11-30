-- Prove2me | Theorems.hex_13.hex_dc.Thm_Formalism_CohomologicalDescent_Symmetrization_iota_sub_smul
-- name    : Formalism.CohomologicalDescent.Symmetrization.iota_sub_smul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T16:37:38.663226+00:00
-- url     : https://prove2.me/theorems/13dc710e-9fb7-43f2-9b6b-770e529ea605
-- title:
--   Symmetrization: iota sub smul
-- statement:
--   The Symmetrization construction uses the iota sub smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/Symmetrization.lean#L1974-L1978
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/Symmetrization.lean#L1974-L1978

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
open Polynomial
open Polynomial
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.Symmetrization

theorem Formalism.CohomologicalDescent.Symmetrization.iota_sub_smul {k V P R : Type} [Field k] [AddCommGroup V] [Module k V] [DecidableEq P] [DecidableEq R]
    [Fintype P] [Fintype R] (S : HidaSetting k V P R) (n : ℕ) (v1 v2 : V) (r : k) (m : Sym (R × P) n) :
    S.iota n (v1 - r • v2) m = S.iota n v1 m - r • S.iota n v2 m := by sorry
