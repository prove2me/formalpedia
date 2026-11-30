-- Prove2me | solution 1 for PI.SzEatI.W.dec_real
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T12:26:51.735872+00:00
-- url     : https://prove2.me/submissions/69f0c6e7-2f97-4420-b147-7430da0a8b7b

import Definitions.hex_32.hex_c6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SizeAbsorption_BDivXNonneg
import Definitions.hex_02.hex_54.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SizeAbsorption_PrimeWeightedRemainderBound

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.SzEatI PI.SzEatI.W
open Formalism.BasicNotions Formalism.MainNotions.G
namespace PI.SzEatI.W
theorem _root_.solution (lp M gm T B c6 s p C N1 N2 lY d1 Nm l d2 : ℝ) (hlp : lp ≠ 0) :
    lp * (M + gm * T * B + c6 * s / p + C * N1 * N2 * (lY / lp + 1) +
        (d1 * C * Nm ^ 2 * (l / lp) + d2 * T * (l / lp) ^ 2) - M) =
      lp * (gm * T * B) + lp * (c6 * s / p) + C * N1 * N2 * (lY + lp) +
        (d1 * C * Nm ^ 2 * l + d2 * T * l ^ 2 / lp) := by
  field_simp
  ring
end PI.SzEatI.W
