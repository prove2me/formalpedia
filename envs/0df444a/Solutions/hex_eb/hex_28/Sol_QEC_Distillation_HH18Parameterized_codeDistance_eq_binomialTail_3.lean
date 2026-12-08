-- Prove2me | solution 3 for QEC.Distillation.HH18Parameterized.codeDistance_eq_binomialTail
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:05:15.329732+00:00
-- url     : https://prove2.me/submissions/f64c686d-6daf-40a8-9d8a-6e18e5a45cb2

import Definitions.hex_73.hex_48.Def_QEC_Distillation_LowOverheadProtocol_Core_NoisyInput
import Definitions.hex_bd.hex_30.Def_QEC_Distillation_LowOverheadProtocol_Parameterized_Types
set_option autoImplicit false
noncomputable section
open QEC
open QEC.Distillation
open QEC.Distillation.HH18Parameterized
open Coding Semantics
open Coding.ReedMuller Coding.PuncturedReedMuller
open Semantics.Qubit
attribute [local instance 100] Fintype.ofFinite
theorem solution (r w : Nat) :
    codeDistance r w = binomialTail (r + 1) w := by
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
  | (try unfold codeDistance; try unfold binomialTail; first | rfl | ring | abel | norm_num | simp_all | grind)
