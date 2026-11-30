-- Prove2me | Theorems.hex_1f.hex_39.Thm_Formalism_CohomologicalDescent_Symmetrization_symmetric_action_eq_symMap
-- name    : Formalism.CohomologicalDescent.Symmetrization.symmetric_action_eq_symMap
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T16:32:00.933628+00:00
-- url     : https://prove2.me/theorems/1f39c20f-3e76-5991-8313-254974f56448
-- title:
--   Symmetrization: symmetric action eq sym Map
-- statement:
--   The Symmetrization construction uses the symmetric action eq sym Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/Symmetrization.lean#L1534-L1538
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/Symmetrization.lean#L1534-L1538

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

theorem Formalism.CohomologicalDescent.Symmetrization.symmetric_action_eq_symMap (h3 : MuEquivariant) (S : HidaSetting k V P R) (n : ℕ) (z : Tens R P S.W n) :
    S.act n (toSym k z) = S.mu n z := by sorry
