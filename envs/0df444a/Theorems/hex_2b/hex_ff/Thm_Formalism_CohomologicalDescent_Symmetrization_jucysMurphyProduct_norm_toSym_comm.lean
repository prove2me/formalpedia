-- Prove2me | Theorems.hex_2b.hex_ff.Thm_Formalism_CohomologicalDescent_Symmetrization_jucysMurphyProduct_norm_toSym_comm
-- name    : Formalism.CohomologicalDescent.Symmetrization.jucysMurphyProduct_norm_toSym_comm
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T16:37:18.211542+00:00
-- url     : https://prove2.me/theorems/2bff3c4b-bd37-5818-8144-7ff3d2e2c32f
-- title:
--   Symmetrization: jucys Murphy Product norm to Sym comm
-- statement:
--   The Symmetrization construction uses the jucys Murphy Product norm to Sym comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/Symmetrization.lean#L1555-L1562
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/Symmetrization.lean#L1555-L1562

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
variable {k V P R : Type} [Field k] [CharZero k] [AddCommGroup V] [Module k V] [DecidableEq P] [DecidableEq R]
  [Fintype P] [Fintype R]

theorem Formalism.CohomologicalDescent.Symmetrization.jucysMurphyProduct_norm_toSym_comm (h2 : AAComm) (S : HidaSetting k V P R) (n : ℕ) (z : Tens R P S.W n) :
    AA k S.EW n S.w (NmS k (toSym k z)) = NmS k (toSym k (AA k S.EW n S.w z)) := by sorry
