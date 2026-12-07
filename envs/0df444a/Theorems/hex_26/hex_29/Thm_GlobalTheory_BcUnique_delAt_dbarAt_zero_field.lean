-- Prove2me | Theorems.hex_26.hex_29.Thm_GlobalTheory_BcUnique_delAt_dbarAt_zero_field
-- name    : GlobalTheory.BcUnique.delAt_dbarAt_zero_field
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-07T19:29:15.959663+00:00
-- url     : https://prove2.me/theorems/2629ecee-7182-5c26-8947-f19582075f58
-- title:
--   Bc Unique: del At dbar At zero field
-- statement:
--   The Bc Unique construction uses the del At dbar At zero field property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DdcVanishesOffSupport.lean#L14-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DdcVanishesOffSupport.lean#L14-L19

import Mathlib
import Definitions.hex_50.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AppendVMemFamAtlasTarget
import Definitions.hex_93.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DdcEqOfLocalEq
import Definitions.hex_3f.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DdcVanishesOffSupport
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open Set MeasureTheory Filter
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory GlobalTheory.CxForm GlobalTheory.BcUnique
open scoped ContDiff Real Topology
open GlobalTheory GlobalTheory.BcUnique

theorem GlobalTheory.BcUnique.delAt_dbarAt_zero_field {n : ℕ} (v : V n) : delAt (dbarAt (fun _ : V n => (0 : Alt n))) v = 0 := by sorry
