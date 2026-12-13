-- Prove2me | solution 2 for QEC.Distillation.HH18Protocol.depthTwoRouting_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:22:10.846006+00:00
-- url     : https://prove2.me/submissions/f4218b11-c207-423d-94d3-6e14f17fca94

import Mathlib
import Definitions.hex_e3.hex_1c.Def_QEC_Distillation_LowOverheadProtocol_Core_OutputHandoff
import Definitions.hex_e8.hex_dc.Def_QEC_Distillation_Core_DependentBatch
import Definitions.hex_49.hex_1e.Def_QEC_Distillation_LowOverheadProtocol_Core_Protocol
set_option autoImplicit false
noncomputable section
open QEC
open QEC.Distillation
open QEC.Distillation.HH18Protocol
open Coding Semantics
open Coding.PauliSymplectic
open Semantics.Qubit
open scoped BigOperators
universe u
attribute [local instance 100] Fintype.ofFinite
attribute [local instance] QEC.Distillation.HH18Protocol.instProtocolClassicalDecidable
attribute [local instance] QEC.Distillation.HH18Protocol.instProtocolClassicalDecidable
open Triorthogonal.BH12NoisyInjection
open Triorthogonal.BH12NoisyInjection.OneQubit
open OneQubitMagic
theorem solution
    (parent : Fin resourceCount) (port : BatchOutputPort) :
    depthTwoRouting (parent, port) = (port, parent) := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold depthTwoRouting; try unfold parent; try unfold port; first | rfl | simp_all | ring | omega | grind | aesop)
