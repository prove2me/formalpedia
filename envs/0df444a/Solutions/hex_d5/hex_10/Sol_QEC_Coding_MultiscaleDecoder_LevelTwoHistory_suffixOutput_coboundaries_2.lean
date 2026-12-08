-- Prove2me | solution 2 for QEC.Coding.MultiscaleDecoder.LevelTwoHistory.suffixOutput_coboundaries
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T23:32:52.025325+00:00
-- url     : https://prove2.me/submissions/c87aa6cb-2676-41e5-bf6e-472d7c24d8f3

import Definitions.hex_4f.hex_8b.Def_QEC_Coding_FourDimensionalToricCode_Decoder_Assembly
import Definitions.hex_93.hex_4b.Def_QEC_Coding_FourDimensionalToricCode_Decoder_LevelTwoHistory
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.MultiscaleDecoder QEC.Coding.MultiscaleDecoder.LevelTwoHistory
universe u v
variable {n : Nat}
variable {C0 C1 C2 : LevelIndex (n + 2) → Type u}
variable [∀ i, Fintype (C0 i)] [∀ i, Fintype (C1 i)] [∀ i, Fintype (C2 i)]
theorem solution (D : BDL26DecoderData (n + 2) C0 C1 C2)
    (i : StepIndex n) (O : AssemblyStepOutput D (physicalStep i)) :
    (suffixOutput D i O).componentCoboundaries = O.componentCoboundaries := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
