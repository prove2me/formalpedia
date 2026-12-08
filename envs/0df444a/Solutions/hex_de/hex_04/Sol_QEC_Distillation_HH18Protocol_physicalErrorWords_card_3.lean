-- Prove2me | solution 3 for QEC.Distillation.HH18Protocol.physicalErrorWords_card
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:34:46.075201+00:00
-- url     : https://prove2.me/submissions/237e711a-4bae-4424-991d-f77297847a80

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
  | (try unfold physicalErrorWords.card; try unfold Fintype.card; try unfold PhysicalErrorWord; first | rfl | omega | ring | norm_num | simp_all | grind)
