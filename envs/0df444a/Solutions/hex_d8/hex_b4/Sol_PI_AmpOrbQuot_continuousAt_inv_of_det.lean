-- Prove2me | solution 1 for PI.AmpOrbQuot.continuousAt_inv_of_det
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-12-02T01:40:46.945693+00:00
-- url     : https://prove2.me/submissions/f3380d23-5892-4410-a31e-a68a02bc342a

import Definitions.hex_40.hex_f5.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitQuotientTopology_ContinuousAtInvOfDet
import Definitions.hex_04.hex_2d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitQuotientTopology_MeasurableStabActOne
import Mathlib.Tactic
set_option maxHeartbeats 1000000

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Measure Topology Set
open scoped ENNReal
noncomputable section
open PI PI.AmpOrbQuot
open Formalism.QuantumDeterminants Formalism.MainNotions.S PI.AmpRootCommon
variable {k r : ℕ}
theorem _root_.solution {a : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ} (h : a.det ≠ 0) :
    ContinuousAt (Inv.inv : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ → _) a  := by
  first
    | exact continuousAt_matrix_inv a (by rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ h)
    | exact continuousAt_matrix_inv a (by rw [Ring.inverse_eq_inv']; exact (continuousAt_inv₀ h))

