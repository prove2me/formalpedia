-- Prove2me | solution 2 for PI.InvTopW.continuous_coord
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:38:03.390104+00:00
-- url     : https://prove2.me/submissions/bb2b0018-11e8-4989-a0ec-c47eb84afbef

import Mathlib
import Definitions.hex_6c.hex_e6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_InvariantTopologyComparison_EntriesLat
import Definitions.hex_10.hex_92.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_InvariantTopologyComparison_LinearIndependentOneBeta
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.InvTopW
open NumberField IsDedekindDomain Matrix Topology Filter
open scoped TensorProduct Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open Formalism.MainNotions.S (AutInst uMat)
open Formalism.L2.SG.AdBridge
variable (I : AutInst)
theorem solution (k : Fin 2) : Continuous (coord I k) := by 
  first | fun_prop | continuity | exact continuous_const | exact continuous_id | (refine continuous_pi fun _ => ?_; fun_prop)
