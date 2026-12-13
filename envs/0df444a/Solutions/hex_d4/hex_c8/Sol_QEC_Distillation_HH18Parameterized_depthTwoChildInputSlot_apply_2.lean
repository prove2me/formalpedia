-- Prove2me | solution 2 for QEC.Distillation.HH18Parameterized.depthTwoChildInputSlot_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:22:16.090267+00:00
-- url     : https://prove2.me/submissions/28b9c3d4-9b4d-4545-9f71-b9f175b9b499

import Mathlib
import Definitions.hex_e8.hex_dc.Def_QEC_Distillation_Core_DependentBatch
import Definitions.hex_fe.hex_8c.Def_QEC_Distillation_LowOverheadProtocol_Parameterized_ResourceMeasurement
import Definitions.hex_7a.hex_c2.Def_QEC_Distillation_LowOverheadProtocol_Parameterized_SelectedPort
import Definitions.hex_52.hex_2c.Def_QEC_Distillation_LowOverheadProtocol_Parameterized_DepthTwoRouting
set_option autoImplicit false
noncomputable section
open QEC
open QEC.Distillation
open QEC.Distillation.HH18Parameterized
open Coding Semantics
open Coding.PauliSymplectic
open Coding.ReedMuller Coding.PuncturedReedMuller
open Semantics.Qubit
open scoped BigOperators
open Triorthogonal.BH12NoisyInjection
open Triorthogonal.BH12NoisyInjection.OneQubit
attribute [local instance 100] Fintype.ofFinite
theorem solution (m w : Nat)
    (child : LogicalSite m w) (parent : Fin (physicalInputCount m w)) :
    depthTwoChildInputSlot m w child parent = (child, parent) := by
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
  | (try unfold depthTwoChildInputSlot; try unfold child; try unfold parent; first | rfl | simp_all | ring | omega | grind | aesop)
