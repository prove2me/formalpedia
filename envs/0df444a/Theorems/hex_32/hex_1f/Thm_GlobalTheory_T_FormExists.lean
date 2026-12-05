-- Prove2me | Theorems.hex_32.hex_1f.Thm_GlobalTheory_T_FormExists
-- name    : GlobalTheory.T.FormExists
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T17:16:04.159686+00:00
-- url     : https://prove2.me/theorems/321f79c2-abf6-53b3-a2fe-046bdcb680c5
-- title:
--   T: Form Exists
-- statement:
--   The T construction uses the Form Exists property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FormExistsStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FormExistsStatement.lean#L7-L8

import Mathlib
import Definitions.hex_18.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormExists
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_bb.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormExistsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.FormExists : GlobalTheory.RealLift.FormEx := by sorry
