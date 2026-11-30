-- Prove2me | solution 1 for Formalism.MainNotions.flipTwoThree.le_sq_of_le_sqrt_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T22:22:57.807866+00:00
-- url     : https://prove2.me/submissions/89751fcf-5dfb-48f5-8463-2a9f4efd1bc3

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
open Formalism.BasicNotions NumberField
namespace Formalism.MainNotions.flipTwoThree
theorem _root_.solution {t r : ℝ} (ht : 0 ≤ t) (hr : 0 ≤ r) (h : t ≤ Real.sqrt t * r) : t ≤ r ^ 2 := by
  have hs := Real.sqrt_nonneg t
  have ht2 := Real.sq_sqrt ht
  nlinarith [sq_nonneg (r - Real.sqrt t)]
end Formalism.MainNotions.flipTwoThree
