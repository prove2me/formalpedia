-- Prove2me | Theorems.hex_34.hex_0f.Thm_P2M_GlobalTheory_TensorHW_same_of_pos__e566b5a37044
-- name    : P2M_GlobalTheory_TensorHW_same_of_pos__e566b5a37044
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T08:55:22.773793+00:00
-- url     : https://prove2.me/theorems/340f0227-79d8-4900-a65a-979550b3d754
-- title:
--   P2 M Global Theory Tensor HW same of pos  e566b5a37044: P2 M Global Theory Tensor HW same of pos  e566b5a37044
-- statement:
--   The P2 M Global Theory Tensor HW same of pos  e566b5a37044 construction uses the P2 M Global Theory Tensor HW same of pos  e566b5a37044 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/HighestWeightTensor.lean#L17-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/HighestWeightTensor.lean#L17-L18

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_c2.hex_14.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HighestWeightTensor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible
open GlobalTheory GlobalTheory.TensorHW
variable {p q : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]

theorem P2M_GlobalTheory_TensorHW_same_of_pos__e566b5a37044 {a b : Ix p q} (h : posC a b) : sameBlock b a := by sorry

alias «GlobalTheory».«TensorHW».«same_of_pos'» := P2M_GlobalTheory_TensorHW_same_of_pos__e566b5a37044
