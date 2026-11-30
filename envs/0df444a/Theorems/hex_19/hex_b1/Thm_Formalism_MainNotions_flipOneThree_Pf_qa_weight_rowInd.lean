-- Prove2me | Theorems.hex_19.hex_b1.Thm_Formalism_MainNotions_flipOneThree_Pf_qa_weight_rowInd
-- name    : Formalism.MainNotions.flipOneThree.Pf.qa_weight_rowInd
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T21:01:31.750477+00:00
-- url     : https://prove2.me/theorems/19b16888-7523-54c4-8a85-4313d7c2d5d2
-- title:
--   Pf: qa weight row Ind
-- statement:
--   The Pf construction uses the qa weight row Ind property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/HermitianTensor/QaWeightRowInd.lean#L61-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/HermitianTensor/QaWeightRowInd.lean#L61-L71

import Definitions.hex_13.hex_f2.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_CoeffSumMonomialLinear
import Definitions.hex_00.hex_e1.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_QaWeightRowInd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.GradedWeylDivisibility MvPolynomial

theorem Formalism.MainNotions.flipOneThree.Pf.qa_weight_rowInd {k n : ℕ} (a : Fin k) (u : Fin k × Fin n →₀ ℕ) :
    Finsupp.weight (rowInd a) u = rowDeg u a := by sorry
