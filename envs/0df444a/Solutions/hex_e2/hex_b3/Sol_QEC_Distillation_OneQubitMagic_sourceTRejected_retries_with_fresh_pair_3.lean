-- Prove2me | solution 3 for QEC.Distillation.OneQubitMagic.sourceTRejected_retries_with_fresh_pair
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:05:30.641649+00:00
-- url     : https://prove2.me/submissions/d6e1feac-b1b9-4d1d-b5c4-cda785fda2c3

import Definitions.hex_bd.hex_46.Def_QEC_Distillation_Universality_OneQubitMagic
import Definitions.hex_5a.hex_13.Def_QEC_Distillation_Core_MagicStateProtocol
import Definitions.hex_c2.hex_bd.Def_QEC_Distillation_TwoQubitOperations_Core
import Definitions.hex_72.hex_db.Def_QEC_Distillation_Universality_TResourcePhase
set_option autoImplicit false
noncomputable section
open QEC
open QEC.Distillation
open QEC.Distillation.OneQubitMagic
open Semantics Semantics.Qubit
open TwoQubit
open scoped InnerProductSpace TensorProduct
theorem solution :
    sourceTOutcomeAction .rejected = .retryWithFreshPair := by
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
  | (try unfold sourceTOutcomeAction; try unfold rejected; try unfold retryWithFreshPair; first | rfl | ring | abel | norm_num | simp_all | grind)
