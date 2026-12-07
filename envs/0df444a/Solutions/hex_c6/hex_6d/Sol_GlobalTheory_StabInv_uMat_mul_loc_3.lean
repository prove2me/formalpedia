-- Prove2me | solution 3 for GlobalTheory.StabInv.uMat_mul_loc
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T11:08:29.92533+00:00
-- url     : https://prove2.me/submissions/f5c99829-c764-4ef6-a68a-561fc07d71fc

import Mathlib
import Definitions.hex_cc.hex_64.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_LocWSOf
import Definitions.hex_53.hex_d1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_VolPin
import Definitions.hex_9a.hex_3a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacobianCoordinates
import Definitions.hex_28.hex_9f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_EquivPf
import Definitions.hex_23.hex_57.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_AmpRelAtPt
import Definitions.hex_30.hex_ea.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SigmaFiniteOfHaar
import Definitions.hex_65.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CellRep
import Definitions.hex_85.hex_85.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UMatMulLoc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical ENNReal
open Matrix MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.Full Formalism.L2.SG.PackageTie2 Formalism.L2.SG.LocWSOf
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.StabInv
open Formalism.QuantumDeterminants Formalism.L2.SG.Pf.WuDec Formalism.L2.SG.Pf.EquivPf Formalism.L2.SG.Pf.Choice
theorem solution {n : ℕ} {ε : Fin n → Bool} (a b : Formalism.REAL.UJ ε) : uMat (a * b) = uMat a * uMat b := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
