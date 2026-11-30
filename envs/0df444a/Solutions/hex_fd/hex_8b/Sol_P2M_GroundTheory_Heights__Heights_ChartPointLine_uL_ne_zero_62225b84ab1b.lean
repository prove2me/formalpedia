-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_ChartPointLine_uL_ne_zero_62225b84ab1b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T08:02:32.108809+00:00
-- url     : https://prove2.me/submissions/dd04ca4d-5bac-4ec5-b9d0-00521020e915

import Mathlib
import Definitions.hex_7b.hex_ec.Def_GroundTheory_HeightsAndTheta_Heights_VerticalDivisors_OfFreeParAlgIndep
import Definitions.hex_51.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_LineInhabitant
import Definitions.hex_50.hex_57.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_StatementsChartPointSeparable

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial
noncomputable section
open GroundTheory.Heights₂.Heights.ChartPointLine
namespace GroundTheory.Heights₂.Heights.ChartPointLine
theorem _root_.solution (q : Fin 1 × Fin 2) : uL q ≠ 0 := by
  intro h
  have hinj := IsFractionRing.injective (MvPolynomial (Fin 1 × Fin 2) ℚ) KL
  exact X_ne_zero (R := ℚ) q (hinj (by rw [map_zero]; exact h))
end GroundTheory.Heights₂.Heights.ChartPointLine
