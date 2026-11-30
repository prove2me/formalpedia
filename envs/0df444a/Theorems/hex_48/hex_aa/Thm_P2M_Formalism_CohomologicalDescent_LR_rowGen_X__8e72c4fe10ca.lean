-- Prove2me | Theorems.hex_48.hex_aa.Thm_P2M_Formalism_CohomologicalDescent_LR_rowGen_X__8e72c4fe10ca
-- name    : P2M_Formalism_CohomologicalDescent_LR_rowGen_X__8e72c4fe10ca
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T14:58:18.651404+00:00
-- url     : https://prove2.me/theorems/48aa63a3-3eb7-411c-ba2b-56898173c437
-- title:
--   P2 M Formalism Cohomological Descent LR row Gen X  8e72c4fe10ca: P2 M Formalism Cohomological Descent LR row Gen X  8e72c4fe10ca
-- statement:
--   The P2 M Formalism Cohomological Descent LR row Gen X  8e72c4fe10ca construction uses the P2 M Formalism Cohomological Descent LR row Gen X  8e72c4fe10ca property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/RowGenDerivative.lean#L68-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/RowGenDerivative.lean#L68-L71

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

theorem P2M_Formalism_CohomologicalDescent_LR_rowGen_X__8e72c4fe10ca {r n : ℕ} (a b : Fin r) (v : Fin r × Fin n) :
    rowGen ℚ a b (X v) = Polynomial.C (X v) +
      (if v.1 = b then Polynomial.X * Polynomial.C (X (a, v.2)) else 0) := by sorry

alias «Formalism».«CohomologicalDescent».«LR».«rowGen_X'» := P2M_Formalism_CohomologicalDescent_LR_rowGen_X__8e72c4fe10ca
