-- Prove2me | solution 2 for QEC.Distillation.Ngu24Binary.binaryTripleSupport_card
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:30:50.564338+00:00
-- url     : https://prove2.me/submissions/6fc584a8-a270-46b0-a844-deb14259252c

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
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
