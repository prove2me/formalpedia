-- Prove2me | solution 2 for QEC.Distillation.HH18Protocol.physicalErrorWords_card
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:32:17.953571+00:00
-- url     : https://prove2.me/submissions/4b47c9fc-3b80-4593-9f6f-3f9cc822e1de

import Definitions.hex_99.hex_14.Def_QEC_Distillation_LowOverheadProtocol_Core_PhysicalTypes
import Definitions.hex_42.hex_d4.Def_QEC_Distillation_LowOverheadProtocol_Core_Postselection
import Definitions.hex_8e.hex_f8.Def_QEC_Distillation_Triorthogonal_NoisyInjection
import Definitions.hex_c4.hex_49.Def_QEC_Distillation_LowOverheadProtocol_Core_ResourcePreparation
set_option autoImplicit false
noncomputable section
open QEC
open QEC.Distillation
open QEC.Distillation.HH18Protocol
open Coding Semantics
open Coding.PauliSymplectic
open Semantics.Qubit
open scoped BigOperators
attribute [local instance 100] Fintype.ofFinite
attribute [local instance] QEC.Distillation.HH18Protocol.instClassicalDecidable
theorem solution :
    physicalErrorWords.card = Fintype.card PhysicalErrorWord := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
