-- Prove2me | Theorems.hex_2a.hex_66.Thm_Formalism_MainNotions_flipTwoThree_familyOpNorm_of_theta_mass
-- name    : Formalism.MainNotions.flipTwoThree.familyOpNorm_of_theta_mass
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T13:03:59.81005+00:00
-- url     : https://prove2.me/theorems/2a669c4a-ecb1-55a5-8e37-1fbc51d17a52
-- title:
--   flip Two Three: family Op Norm of theta mass
-- statement:
--   The flip Two Three construction uses the family Op Norm of theta mass property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/IntegrableOfContinuousCircleMeasure.lean#L3160-L3161
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/IntegrableOfContinuousCircleMeasure.lean#L3160-L3161

import Definitions.hex_10.hex_e6.Def_Formalism_SharpRestriction_GlobalSchurBounds_FlipTwoThree
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_7f.hex_c9.Def_Formalism_LogVandermondeBounds_HookGammaAmgmMultinomialBounds
import Definitions.hex_6e.hex_44.Def_Formalism_GL3MeanSquares_TraceIntegralityResults
import Definitions.hex_76.hex_06.Def_Formalism_SharpRestriction_GlobalSchurBounds_IntegrableOfContinuousCircleMeasure
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipTwoThree
open Formalism.BasicNotions

theorem Formalism.MainNotions.flipTwoThree.familyOpNorm_of_theta_mass {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps) (h2 : admF2 Fm) (h1 : ConclusionF1 Fm) : ConclusionF2 Fm := by sorry
