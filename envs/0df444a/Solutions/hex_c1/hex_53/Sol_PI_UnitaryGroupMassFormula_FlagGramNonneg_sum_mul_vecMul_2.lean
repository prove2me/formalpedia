-- Prove2me | solution 2 for PI.UnitaryGroupMassFormula.FlagGramNonneg.sum_mul_vecMul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:54:13.88648+00:00
-- url     : https://prove2.me/submissions/3fb70346-3d00-46ec-bd87-f98c79a9ea31

import Definitions.hex_48.hex_0c.Def_Formalism_PeriodIntegrals_FlagGramNonneg
import Definitions.hex_9a.hex_75.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FlagGramNonnegativity_SumMulCommMulVec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix PI.FlagGramNonneg
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.FlagGramNonneg
variable {E : Type} [Field E] [StarRing E] {V : Type} [AddCommGroup V] [Module E V]
theorem solution {n : Type} [Fintype n] (A : Matrix n n E) (w : n → E) (c : n) :
    ∑ a, w a * A a c = (w ᵥ* A) c := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
