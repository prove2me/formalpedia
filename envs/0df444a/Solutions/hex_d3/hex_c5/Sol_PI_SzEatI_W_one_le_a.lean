-- Prove2me | solution 1 for PI.SzEatI.W.one_le_a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T12:20:13.543559+00:00
-- url     : https://prove2.me/submissions/8dafdae2-4a89-43c1-a969-6cd198dc2948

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
variable {D : D7} (L : SizeData₂ D)
namespace PI.SzEatI.W
theorem _root_.solution : 1 ≤ L.sc.a := by
  unfold Formalism.BasicNotions.Scale.a Formalism.BasicNotions.Scale.b
  have hx := L.sc.one_lt_alt
  have he : 1 ≤ Real.exp L.sc.L := by
    apply Real.one_le_exp
    unfold Formalism.BasicNotions.Scale.L
    exact Real.rpow_nonneg (by linarith) _
  nlinarith
end PI.SzEatI.W
