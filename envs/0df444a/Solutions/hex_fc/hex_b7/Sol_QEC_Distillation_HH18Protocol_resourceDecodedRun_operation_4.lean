-- Prove2me | solution 4 for QEC.Distillation.HH18Protocol.resourceDecodedRun_operation
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T16:24:55.282+00:00
-- url     : https://prove2.me/submissions/7c834268-264d-4672-9fa1-b5c1f8bf5174

import Definitions.hex_23.hex_a8.Def_QEC_Distillation_LowOverheadProtocol_Core_PhysicalEndpoint
import Definitions.hex_7c.hex_00.Def_QEC_Distillation_LowOverheadProtocol_Core_Decoder
import Definitions.hex_ca.hex_63.Def_QEC_Distillation_LowOverheadProtocol_Core_NormalizedRun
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
attribute [local instance] QEC.Distillation.HH18Protocol.instNormalizedRunClassicalDecidable
theorem solution
    (inputs : ResourceInput resourceCount QubitSpace) :
    (resourceDecodedRun inputs).operation = decodedOperation := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold resourceDecodedRun; try unfold inputs; try unfold operation; first | rfl | ring | abel | norm_num | simp_all | grind)
