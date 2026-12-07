-- Prove2me | solution 2 for Formalism.L2.SG.Pf.MeasInfW.rv_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:09:42.08581+00:00
-- url     : https://prove2.me/submissions/931e2cfb-b7a5-43a6-b679-3e00c9c8ef9a

import Mathlib
import Definitions.hex_95.hex_fe.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_InfiniteMeasureTransfer_ConjSubMulVec
import Definitions.hex_b9.hex_ad.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_InfiniteMeasureTransfer_NilpotentMeasureRecursion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix Formalism.L2.SG.AdBridge Formalism.L2.SG.HidaSetting
open scoped TensorProduct Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open Formalism.MainNotions.S (AutInst uMat)
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.MeasInfW
variable (I : AutInst) (hb : Formalism.L2.SG.AdBridge.AdBridgeIso I)
theorem solution (v : InfinitePlace I.F) (x : Fin I.n → I.E) : rv I v x = (I.P v)⁻¹ *ᵥ phV I v x := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
