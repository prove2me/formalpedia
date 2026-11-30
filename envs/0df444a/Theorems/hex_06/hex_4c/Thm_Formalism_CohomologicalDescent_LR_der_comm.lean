-- Prove2me | Theorems.hex_06.hex_4c.Thm_Formalism_CohomologicalDescent_LR_der_comm
-- name    : Formalism.CohomologicalDescent.LR.der_comm
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T21:37:17.813958+00:00
-- url     : https://prove2.me/theorems/064c5a3e-5ac0-54e6-9454-6aa94be3567b
-- title:
--   LR: der comm
-- statement:
--   The LR construction uses the der comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/RowGenDerivative.lean#L23-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/RowGenDerivative.lean#L23-L66

import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_0a.hex_ee.Def_Formalism_GradedWeylDivisibility_StatementE
import Definitions.hex_0f.hex_60.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_FockQHW
import Definitions.hex_36.hex_35.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_FockQWordAdj
import Definitions.hex_f0.hex_bc.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_BinaryFormsExample
import Definitions.hex_dd.hex_b5.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_RowGenDerivative
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.LR
open Formalism.GradedWeylDivisibility

theorem Formalism.CohomologicalDescent.LR.der_comm {r n : ℕ} (a b c d : Fin r) (f : MvPolynomial (Fin r × Fin n) ℚ) :
    der r n a b (der r n c d f) - der r n c d (der r n a b f) =
      (if b = c then der r n a d f else 0) - (if d = a then der r n c b f else 0) := by sorry
