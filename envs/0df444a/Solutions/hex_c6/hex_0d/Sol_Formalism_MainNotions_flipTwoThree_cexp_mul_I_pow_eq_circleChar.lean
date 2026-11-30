-- Prove2me | solution 1 for Formalism.MainNotions.flipTwoThree.cexp_mul_I_pow_eq_circleChar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T22:28:08.068614+00:00
-- url     : https://prove2.me/submissions/6689731e-a596-4d79-aa66-17602f63d44b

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
open MeasureTheory Complex
namespace Formalism.MainNotions.flipTwoThree
theorem _root_.solution (n : ℕ) (t : ℝ) : cexp ((t : ℂ) * I) ^ n = E1 n t := by
  rw [← Complex.exp_nat_mul]
  unfold E1
  congr 1
  push_cast
  ring
end Formalism.MainNotions.flipTwoThree
