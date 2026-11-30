-- Prove2me | solution 1 for P2M_Formalism_L2_SG_Pf_MeasInfW_hPP__eb0de2ee8dae
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T03:46:22.610125+00:00
-- url     : https://prove2.me/submissions/f628ee97-5c6c-40a0-93b1-748ddf0d094d

import Mathlib
import Definitions.hex_bc.hex_40.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_InfiniteMeasureTransfer_MeasureIsomorphismAtInfinity
import Definitions.hex_95.hex_fe.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_InfiniteMeasureTransfer_ConjSubMulVec
import Theorems.hex_0d.hex_3a.Thm_Formalism_L2_SG_Pf_MeasInfW_hPP

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix Formalism.L2.SG.AdBridge
open scoped TensorProduct Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open Formalism.MainNotions.S (AutInst uMat)
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.MeasInfW
variable (I : AutInst)
namespace Formalism.L2.SG.Pf.MeasInfW
theorem _root_.solution (v : InfinitePlace I.F) : ((I.P v)⁻¹)ᴴ * (I.P v)ᴴ = 1 := by
  rw [← Matrix.conjTranspose_mul, hPP I v, Matrix.conjTranspose_one]
end Formalism.L2.SG.Pf.MeasInfW
