-- Prove2me | solution 2 for Formalism.InvariantFactorPaths.PW.GAe_E
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:07:41.384289+00:00
-- url     : https://prove2.me/submissions/4e9ca2ef-cbdf-4b14-975e-ed286fee21ef

import Definitions.hex_33.hex_1e.Def_Formalism_ThetaLogCoordinates_TraceIsometryWeights_HasLatBasis
import Definitions.hex_e1.hex_b9.Def_Formalism_ThetaLogCoordinates_TraceIsometryWeights_SchurTraceProofs_WeightCompApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.InvariantFactorPaths Formalism.InvariantFactorPaths.PW
open Formalism.GM.M Formalism.GM.DimensionMonotonicity MvPolynomial Finset
variable {p : ℕ} [Fact p.Prime] {N r n : ℕ}
theorem solution (LL : Letters N) (j : ℕ) (e : Fin n ↪o Fin r) (a b : Fin n) :
    (GAe p LL j e).E a b = glAct p LL j (e a) (e b) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
