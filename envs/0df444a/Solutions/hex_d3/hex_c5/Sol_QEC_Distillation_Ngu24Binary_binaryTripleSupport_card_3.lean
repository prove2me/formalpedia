-- Prove2me | solution 3 for QEC.Distillation.Ngu24Binary.binaryTripleSupport_card
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:23:36.729373+00:00
-- url     : https://prove2.me/submissions/62a08abb-2f59-4a83-9900-1d23cf84641d

import Definitions.hex_e7.hex_8d.Def_QEC_Coding_FiniteFieldMultiplication_Selector
import Definitions.hex_89.hex_be.Def_QEC_Distillation_MultiplicativeQuditProtocol_Register
import Definitions.hex_34.hex_11.Def_QEC_Distillation_MultiplicativeQuditProtocol_BinaryTriples
set_option autoImplicit false
noncomputable section
open QEC QEC.Distillation QEC.Distillation.Ngu24Binary
open Coding
open scoped BigOperators
universe u
variable (J : Type u)
variable [Fintype J]
theorem solution (x : J × Fin 512) :
    (binaryTripleSupport J x).card = 3 := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold binaryTripleSupport; try unfold card; first | rfl | omega | ring | norm_num | simp_all | grind)
