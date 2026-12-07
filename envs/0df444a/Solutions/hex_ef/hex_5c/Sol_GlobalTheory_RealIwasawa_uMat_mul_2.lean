-- Prove2me | solution 2 for GlobalTheory.RealIwasawa.uMat_mul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T09:35:04.048539+00:00
-- url     : https://prove2.me/submissions/7344a267-5933-4203-9174-36f4a57591ad

import Mathlib
import Definitions.hex_bf.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsGaugeAll
import Definitions.hex_bb.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ExistsUnitaryCommMulEqOfGram
import Definitions.hex_56.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IwasawaDecompositionUnitaryIsotropicFlag
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
noncomputable section
open GlobalTheory GlobalTheory.RealIwasawa
open Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
variable {n : ℕ}
variable {ε : Fin n → Bool}
theorem solution (g h : Formalism.REAL.UJ ε) : uMat (g * h) = uMat g * uMat h := by 
  first | rfl | exact map_zero _ | exact map_one _ | exact map_add _ _ _ | exact map_sub _ _ _ | exact map_neg _ _ | exact map_mul _ _ _ | exact map_smul _ _ _ | (ext; simp) | simp | ring | omega
