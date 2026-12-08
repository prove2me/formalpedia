-- Prove2me | solution 3 for Formalism.QuantumDeterminants.BesselUnipotentEquiv.of_lmulM
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:10:39.315816+00:00
-- url     : https://prove2.me/submissions/4d259ab4-ccf5-47ed-b3b6-eb9e8e10445b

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
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold Matrix.of; try unfold lmulM; first | rfl | omega | ring | norm_num | simp_all | grind)
