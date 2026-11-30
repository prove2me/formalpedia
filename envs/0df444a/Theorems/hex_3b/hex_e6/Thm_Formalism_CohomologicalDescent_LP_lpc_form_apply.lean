-- Prove2me | Theorems.hex_3b.hex_e6.Thm_Formalism_CohomologicalDescent_LP_lpc_form_apply
-- name    : Formalism.CohomologicalDescent.LP.lpc_form_apply
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T11:31:38.918775+00:00
-- url     : https://prove2.me/theorems/3be6ab56-581a-5b82-a878-4410cf3d4a14
-- title:
--   LP: lpc form apply
-- statement:
--   The LP construction uses the lpc form apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/LpcDpartCommEps.lean#L163-L165
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/LpcDpartCommEps.lean#L163-L165

import Definitions.hex_44.hex_46.Def_Formalism_PieriBlockIdeals_StatementLP
import Definitions.hex_f0.hex_bc.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_BinaryFormsExample
import Definitions.hex_a1.hex_6b.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_LpcDpartCommEps
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.LP
open Formalism.CohomologicalDescent.Symmetrization Formalism.CohomologicalDescent.BinaryFormsExample
variable {K R P M : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [AddCommGroup M] [Module K M]
  [Fintype R] [Fintype P] [DecidableEq R] [DecidableEq P] {n : ℕ}

theorem Formalism.CohomologicalDescent.LP.lpc_form_apply (B : LinearMap.BilinForm K M) (x y : Tens R P M n) :
    tensForm n B x y = ∑ g, B (x g) (y g) := by sorry
