-- Prove2me | solution 3 for Formalism.L2.SG.Pf.Jac.of_mm
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:46:03.321708+00:00
-- url     : https://prove2.me/submissions/e67a2ab5-d5da-40e7-a41b-d5e6cdd9e780

import Mathlib
import Definitions.hex_3c.hex_67.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacConst
import Definitions.hex_8b.hex_e7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeLemma3
import Definitions.hex_78.hex_63.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSB
import Definitions.hex_88.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralAeConvergenceContinuity
import Definitions.hex_b9.hex_3b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacConstPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Jac
open Formalism.QuantumDeterminants
variable {k r : ℕ}
theorem solution (A B : Mt k r) : Matrix.of (mm A B) = Matrix.of A * Matrix.of B := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold Matrix.of; first | rfl | ring | abel | norm_num | simp_all | grind)
