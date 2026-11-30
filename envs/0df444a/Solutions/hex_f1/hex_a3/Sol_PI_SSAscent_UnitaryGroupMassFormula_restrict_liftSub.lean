-- Prove2me | solution 1 for PI.SSAscent.UnitaryGroupMassFormula.restrict_liftSub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T02:27:36.328475+00:00
-- url     : https://prove2.me/submissions/73d020ef-9eaf-44f3-a424-e25453883a27

import Mathlib
import Definitions.hex_8c.hex_80.Def_Formalism_PeriodIntegrals_SSAscent
import Definitions.hex_96.hex_9c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemisimpleTraceForm_TraceNilStep
import Definitions.hex_a3.hex_cf.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemisimpleTraceForm_IsSemisimpleOfIsSSRep

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PI PI.SSAscent PI.SSAscent.UnitaryGroupMassFormula
open PI.SSAscent
open Matrix
variable {k : Type} [Field k] {a : ℕ}
namespace PI.SSAscent.UnitaryGroupMassFormula
theorem _root_.solution (A : Subalgebra k (Matrix (Fin a) (Fin a) k)) (W : Submodule k (Fin a → k))
    (h : A ≤ stabAlg W) : (liftSub A W h).restrictScalars k = W := by
  ext v
  exact Iff.rfl
end PI.SSAscent.UnitaryGroupMassFormula
