-- Prove2me | Theorems.hex_0b.hex_57.Thm_Formalism_CohomologicalDescent_BinaryFormsExample_sum_diagFirst_eq_smul
-- name    : Formalism.CohomologicalDescent.BinaryFormsExample.sum_diagFirst_eq_smul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T16:28:55.003322+00:00
-- url     : https://prove2.me/theorems/0b573a9a-cc0f-5ce7-9f31-063197d4588c
-- title:
--   Binary Forms Example: sum diag First eq smul
-- statement:
--   The Binary Forms Example construction uses the sum diag First eq smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/BinaryFormsExample.lean#L122-L134
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/BinaryFormsExample.lean#L122-L134

import Definitions.hex_23.hex_34.Def_Formalism_PieriBlockIdeals_LemmaDSkeletonUnit
import Definitions.hex_ef.hex_1b.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_Symmetrization
import Definitions.hex_61.hex_ef.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_DividedPowerZeroZeroVector
import Definitions.hex_f0.hex_bc.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_BinaryFormsExample
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.BinaryFormsExample
open Formalism.CohomologicalDescent.Symmetrization

theorem Formalism.CohomologicalDescent.BinaryFormsExample.sum_diagFirst_eq_smul {k R P M : Type*} [CommRing k] [AddCommGroup M] [Module k M] [DecidableEq R] [DecidableEq P]
    [Fintype P] (w : k) (n : ℕ) (z : Tens R P M n) :
    ∑ α : P, diagX k w α α z = ((Fintype.card P : k) * w - (n : k)) • z := by sorry
