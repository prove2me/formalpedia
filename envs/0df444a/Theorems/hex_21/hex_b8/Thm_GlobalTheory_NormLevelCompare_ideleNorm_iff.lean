-- Prove2me | Theorems.hex_21.hex_b8.Thm_GlobalTheory_NormLevelCompare_ideleNorm_iff
-- name    : GlobalTheory.NormLevelCompare.ideleNorm_iff
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:34:59.772434+00:00
-- url     : https://prove2.me/theorems/21b8dc2d-60ea-4c7c-bf52-66923fa20612
-- title:
--   Norm Level Compare: idele Norm iff
-- statement:
--   The Norm Level Compare construction uses the idele Norm iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsAdeleEquivOfLocal.lean#L590-L593
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsAdeleEquivOfLocal.lean#L590-L593

import Mathlib
import Definitions.hex_bb.hex_97.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_AdelicScalarMultiplier
import Definitions.hex_2b.hex_bf.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_IdeleNormTraceForm
import Definitions.hex_c4.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdeleEquivOfLocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.NormLevelCompare

theorem GlobalTheory.NormLevelCompare.ideleNorm_iff : IndefiniteRowSideFullHecke.IdeleNormTraceForm.IdeleNormScale ↔ IndefiniteRowSideFullHecke.AdelicScalarMultiplier.IdeleNormStatement := by sorry
