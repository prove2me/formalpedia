-- Prove2me | Theorems.hex_1a.hex_e4.Thm_Formalism_CohomologicalDescent_BinaryFormsExample_wordProducts_eq_list_prod
-- name    : Formalism.CohomologicalDescent.BinaryFormsExample.wordProducts_eq_list_prod
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T16:28:53.838482+00:00
-- url     : https://prove2.me/theorems/1ae4c19e-829c-5cf5-a82c-0b24468bdefd
-- title:
--   Binary Forms Example: word Products eq list prod
-- statement:
--   The Binary Forms Example construction uses the word Products eq list prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/BinaryFormsExample.lean#L95-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/BinaryFormsExample.lean#L95-L97

import Definitions.hex_23.hex_34.Def_Formalism_PieriBlockIdeals_LemmaDSkeletonUnit
import Definitions.hex_ef.hex_1b.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_Symmetrization
import Definitions.hex_61.hex_ef.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_DividedPowerZeroZeroVector
import Definitions.hex_f0.hex_bc.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_BinaryFormsExample
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod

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
variable {k V P R : Type*} [CommRing k] [AddCommGroup V] [Module k V] [DecidableEq P] [DecidableEq R]

theorem Formalism.CohomologicalDescent.BinaryFormsExample.wordProducts_eq_list_prod (S : HidaSetting k V P R) {n : ℕ} (g : Fin n → R × P) :
    S.Fw g = ((List.ofFn g).map S.f).prod ∧ S.Ew g = ((List.ofFn g).map S.e).prod := by sorry
