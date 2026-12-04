-- Prove2me | Theorems.hex_25.hex_5d.Thm_GlobalTheory_Contr_contrTensorModels
-- name    : GlobalTheory.Contr.contrTensorModels
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T12:15:13.934654+00:00
-- url     : https://prove2.me/theorems/255dd3aa-9ee7-5bd0-99f5-52f70dd666e9
-- title:
--   Contr: contr Tensor Models
-- statement:
--   The Contr construction uses the contr Tensor Models property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/TprodNeZeroOfNe.lean#L123-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/TprodNeZeroOfNe.lean#L123-L123

import Mathlib
import Definitions.hex_d8.hex_c9.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ContractionTensorModels
import Definitions.hex_ec.hex_14.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TprodNeZeroOfNe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped InnerProductSpace TensorProduct
open GlobalTheory GlobalTheory.Contr
open GlobalTheory.IndefiniteRowSideFullHecke.ContractionTensorModels

theorem GlobalTheory.Contr.contrTensorModels : ContrTensorModels := by sorry
