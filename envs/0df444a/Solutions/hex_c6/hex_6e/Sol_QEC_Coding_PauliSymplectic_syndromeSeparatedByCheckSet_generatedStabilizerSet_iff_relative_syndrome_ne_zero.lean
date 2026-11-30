-- Prove2me | solution 1 for QEC.Coding.PauliSymplectic.syndromeSeparatedByCheckSet_generatedStabilizerSet_iff_relative_syndrome_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T20:09:25.82655+00:00
-- url     : https://prove2.me/submissions/4dc69b71-90da-4011-8722-8df0a4bd22f7

import Definitions.hex_66.hex_c4.Def_QEC_Coding_Core_Definitions
import Definitions.hex_f9.hex_60.Def_QEC_Semantics_ErrorCorrection_CodeSupport
import Definitions.hex_8d.hex_6e.Def_QEC_Semantics_ErrorCorrection_KLRecovery
import Definitions.hex_67.hex_d7.Def_QEC_Semantics_Channels_Kraus
import Definitions.hex_f9.hex_e0.Def_QEC_Semantics_Channels_KrausKnillLaflamme
import Definitions.hex_e1.hex_45.Def_QEC_Semantics_Core_Qubit
import Definitions.hex_f9.hex_59.Def_QEC_Coding_Stabilizer_PauliSemantics
import Theorems.hex_49.hex_8c.Thm_QEC_Coding_PauliSymplectic_checkDistinguishes_generatedStabilizerSet_iff_syndrome_ne_zero

set_option autoImplicit false
noncomputable section
open QEC
open QEC.Coding
open Classical
open scoped BigOperators
universe u w
open QEC.Coding.PauliSymplectic
variable {ι : Type u} [Fintype ι]
variable [DecidableEq ι]
omit [DecidableEq ι]
namespace QEC.Coding.PauliSymplectic
theorem _root_.solution
    {κ : Type w} [Fintype κ] (generators : κ → Binary ι) (E F : Binary ι) :
    syndromeSeparatedByCheckSet (generatedStabilizerSet generators) E F ↔
      stabilizerSyndrome generators (binaryMul (binaryDagger E) F) ≠ 0 := by
  exact checkDistinguishes_generatedStabilizerSet_iff_syndrome_ne_zero generators
    (binaryMul (binaryDagger E) F)
end QEC.Coding.PauliSymplectic
