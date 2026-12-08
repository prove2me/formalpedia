-- Prove2me | solution 3 for QEC.Coding.PauliSymplectic.stabilizerSyndromeBit_eq_zero_iff_commutes
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:05:59.35255+00:00
-- url     : https://prove2.me/submissions/dcb64874-2dc6-455d-8b7a-7b768cbb9f1d

import Definitions.hex_66.hex_c4.Def_QEC_Coding_Core_Definitions
import Definitions.hex_f9.hex_60.Def_QEC_Semantics_ErrorCorrection_CodeSupport
import Definitions.hex_8d.hex_6e.Def_QEC_Semantics_ErrorCorrection_KLRecovery
import Definitions.hex_67.hex_d7.Def_QEC_Semantics_Channels_Kraus
import Definitions.hex_f9.hex_e0.Def_QEC_Semantics_Channels_KrausKnillLaflamme
import Definitions.hex_e1.hex_45.Def_QEC_Semantics_Core_Qubit
import Definitions.hex_f9.hex_59.Def_QEC_Coding_Stabilizer_PauliSemantics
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
theorem solution (M E : Binary ι) :
    stabilizerSyndromeBit M E = 0 ↔ Commutes E M := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold stabilizerSyndromeBit; try unfold Commutes; first | tauto | simp_all | grind | aesop)
