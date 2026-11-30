-- Prove2me | Theorems.hex_27.hex_60.Thm_Formalism_CohomologicalDescent_Symmetrization_contract_zero_diagSecond
-- name    : Formalism.CohomologicalDescent.Symmetrization.contract_zero_diagSecond
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T16:31:20.438103+00:00
-- url     : https://prove2.me/theorems/276055de-93bc-54b9-897f-071476f3597d
-- title:
--   Symmetrization: contract zero diag Second
-- statement:
--   The Symmetrization construction uses the contract zero diag Second property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/Symmetrization.lean#L868-L879
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/Symmetrization.lean#L868-L879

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
variable {k V P R : Type*} [CommRing k] [AddCommGroup V] [Module k V] [DecidableEq P] [DecidableEq R]
  [Fintype P] [Fintype R] (S : HidaSetting k V P R)

theorem Formalism.CohomologicalDescent.Symmetrization.contract_zero_diagSecond (n : ℕ) (c d : R) (v : R × P) (z : Tens R P S.W (n + 1)) :
    contr k 0 v (diagY k S.EW c d z) =
      diagY k S.EW c d (contr k 0 v z) + (if v.1 = c then contr k 0 (d, v.2) z else 0) := by sorry
