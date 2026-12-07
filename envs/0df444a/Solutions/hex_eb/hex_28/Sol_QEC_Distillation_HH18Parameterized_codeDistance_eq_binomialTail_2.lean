-- Prove2me | solution 2 for QEC.Distillation.HH18Parameterized.codeDistance_eq_binomialTail
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:31:04.955682+00:00
-- url     : https://prove2.me/submissions/1d686e03-63a2-4ef4-bc9d-afaa9578d341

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
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
