-- Prove2me | solution 2 for GlobalTheory.StabUnfold.coe_Ksub
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:00:58.293315+00:00
-- url     : https://prove2.me/submissions/b7b218f8-5859-430c-a04f-b170651d8044

import Mathlib
import Definitions.hex_26.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_GaugeUnfold
import Definitions.hex_92.hex_94.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsFrameOfHasSignature
import Definitions.hex_d5.hex_51.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsFinEmb
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.StabUnfold
open Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.GaussMean
variable {I : AutInst}
theorem solution (I : AutInst) : (Ksub I : Set I.Gf) = I.Kset := by 
  rfl
