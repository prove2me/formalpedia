-- Prove2me | solution 1 for QEC.Coding.MultiscaleDecoder.LevelTwoHistory.stoppedHistory_syndrome
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-07T14:55:28.164885+00:00
-- url     : https://prove2.me/submissions/443d9468-b99a-481a-b2a9-7a5350f75abc

import Definitions.hex_4f.hex_8b.Def_QEC_Coding_FourDimensionalToricCode_Decoder_Assembly
import Definitions.hex_93.hex_4b.Def_QEC_Coding_FourDimensionalToricCode_Decoder_LevelTwoHistory
import Theorems.hex_49.hex_45.Thm_QEC_Coding_MultiscaleDecoder_historyLiftedCorrection_syndrome_eq


set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.MultiscaleDecoder QEC.Coding.MultiscaleDecoder.LevelTwoHistory
universe u v
variable {n : Nat}
variable {C0 C1 C2 : LevelIndex (n + 2) → Type u}
variable [∀ i, Fintype (C0 i)] [∀ i, Fintype (C1 i)] [∀ i, Fintype (C2 i)]
namespace QEC.Coding.MultiscaleDecoder.LevelTwoHistory
theorem _root_.solution (D : BDL26DecoderData (n + 2) C0 C1 C2)
    (S : AboveTwoSteps D) (B : AuditedBaseDecoder (suffixData D))
    (sigma : D.family.Syndrome (TopIndex (n + 2))) :
    D.family.coboundary1 (TopIndex (n + 2))
      (historyLiftedCorrection (suffixData D) (stoppedHistory D S B sigma)) = sigma.val :=
  historyLiftedCorrection_syndrome_eq (suffixData D) (suffixSteps D S) B sigma
end QEC.Coding.MultiscaleDecoder.LevelTwoHistory
