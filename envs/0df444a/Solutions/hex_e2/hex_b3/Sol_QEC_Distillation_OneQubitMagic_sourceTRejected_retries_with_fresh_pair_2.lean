-- Prove2me | solution 2 for QEC.Distillation.OneQubitMagic.sourceTRejected_retries_with_fresh_pair
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:23:30.479686+00:00
-- url     : https://prove2.me/submissions/27e85b71-157f-48e7-bbf8-04ed5d2c18c0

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
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
