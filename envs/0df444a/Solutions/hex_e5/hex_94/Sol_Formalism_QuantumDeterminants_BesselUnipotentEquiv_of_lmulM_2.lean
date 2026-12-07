-- Prove2me | solution 2 for Formalism.QuantumDeterminants.BesselUnipotentEquiv.of_lmulM
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:49:18.357533+00:00
-- url     : https://prove2.me/submissions/e0df1878-afb7-473f-8714-1cc07264ac28

import Definitions.hex_3e.hex_d0.Def_Formalism_FormalDegreeBessel_StatementBF
import Definitions.hex_93.hex_11.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_UnitaryWeylNormalHolds
import Definitions.hex_74.hex_9c.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_BesselUnipotentEquivHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory
noncomputable section
open Formalism Formalism.QuantumDeterminants
open Formalism.QuantumDeterminants.BesselUnipotentEquiv
variable {k r : ℕ}
theorem solution (a : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ) (x : Mt k r) :
    Matrix.of (lmulM a x) = a * Matrix.of x := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
