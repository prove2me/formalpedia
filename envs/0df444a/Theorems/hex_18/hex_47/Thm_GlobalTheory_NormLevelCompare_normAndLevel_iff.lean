-- Prove2me | Theorems.hex_18.hex_47.Thm_GlobalTheory_NormLevelCompare_normAndLevel_iff
-- name    : GlobalTheory.NormLevelCompare.normAndLevel_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:37:15.154781+00:00
-- url     : https://prove2.me/theorems/1847e889-f666-5c41-9421-4d3f4dff14e7
-- title:
--   Norm Level Compare: norm And Level iff
-- statement:
--   The Norm Level Compare construction uses the norm And Level iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsAdeleEquivOfLocal.lean#L620-L621
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsAdeleEquivOfLocal.lean#L620-L621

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

theorem GlobalTheory.NormLevelCompare.normAndLevel_iff : IndefiniteRowSideFullHecke.IdeleNormTraceForm.NormAndLevel ↔ IndefiniteRowSideFullHecke.AdelicScalarMultiplier.Statement := by sorry
