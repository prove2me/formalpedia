-- Prove2me | Theorems.hex_1a.hex_51.Thm_Formalism_CohomologicalDescent_LR_sum_idx
-- name    : Formalism.CohomologicalDescent.LR.sum_idx
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T21:47:06.88916+00:00
-- url     : https://prove2.me/theorems/1a51135c-ba8d-522c-8530-7473b1d82f7d
-- title:
--   LR: sum idx
-- statement:
--   The LR construction uses the sum idx property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/XiOfDepth2.lean#L46-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/XiOfDepth2.lean#L46-L48

import Definitions.hex_fb.hex_f6.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_LrbPiSingleCast
import Definitions.hex_99.hex_63.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_LrcFockZeroRight
import Definitions.hex_be.hex_e5.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_FsDivMem
import Definitions.hex_a1.hex_85.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_LowerTriangularIntegral
import Definitions.hex_f1.hex_ff.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_HighestWeightMemWZero
import Definitions.hex_2f.hex_d1.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_XiOfDepth2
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
open Formalism.GradedWeylDivisibility Formalism.CohomologicalDescent.Symmetrization Formalism.CohomologicalDescent.BinaryFormsExample

theorem Formalism.CohomologicalDescent.LR.sum_idx {p q : ℕ} (f : Fin (p + q) → ℤ) : ∑ a : Fin p ⊕ Fin q, f (idx p q a) = ∑ a, f a := by sorry
