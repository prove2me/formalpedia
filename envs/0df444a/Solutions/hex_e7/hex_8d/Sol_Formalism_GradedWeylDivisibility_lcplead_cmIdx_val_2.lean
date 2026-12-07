-- Prove2me | solution 2 for Formalism.GradedWeylDivisibility.lcplead_cmIdx_val
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:50:34.942623+00:00
-- url     : https://prove2.me/submissions/f5ed7617-dec9-4d28-ae74-3b466387d5ea

import Definitions.hex_39.hex_1e.Def_Formalism_GradedWeylDivisibility_StatementC
import Definitions.hex_ae.hex_2c.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_LCpleadLemmas
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
open scoped MonomialOrder
noncomputable section
open Formalism Formalism.GradedWeylDivisibility
theorem solution {r n : ℕ} (b : Fin r) (t : Fin n) :
    ((cmIdx r n (b, t) : Fin (n * r)) : ℕ) = b + r * t := by 
  rfl
