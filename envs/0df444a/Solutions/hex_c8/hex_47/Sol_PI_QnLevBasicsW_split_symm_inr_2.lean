-- Prove2me | solution 2 for PI.QnLevBasicsW.split_symm_inr
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:09:51.269672+00:00
-- url     : https://prove2.me/submissions/33b7869c-898e-4124-bfaf-1f59355e6343

import Definitions.hex_5d.hex_38.Def_Formalism_FormalDegreeBessel_StatementRP
import Definitions.hex_4b.hex_1b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelLiftBasics_SplitInvInjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
noncomputable section
open PI PI.QnLevBasicsW
open Formalism.QuantumDeterminants
variable {k i r' : ℕ}
theorem solution (b : Fin (2 * i)) :
    ((split k i r').symm (Sum.inr b)).val = if b.val < i then b.val else b.val + (2 * r' + k + 1) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
