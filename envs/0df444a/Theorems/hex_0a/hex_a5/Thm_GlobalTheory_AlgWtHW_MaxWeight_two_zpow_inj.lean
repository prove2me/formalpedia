-- Prove2me | Theorems.hex_0a.hex_a5.Thm_GlobalTheory_AlgWtHW_MaxWeight_two_zpow_inj
-- name    : GlobalTheory.AlgWtHW.MaxWeight.two_zpow_inj
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:54:28.977682+00:00
-- url     : https://prove2.me/theorems/0aa5a037-65a5-4753-af3b-226ec9f30269
-- title:
--   Max Weight: two zpow inj
-- statement:
--   The Max Weight construction uses the two zpow inj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsTorusWeightMaximizingWeightedSum.lean#L34-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsTorusWeightMaximizingWeightedSum.lean#L34-L40

import Mathlib
import Definitions.hex_e1.hex_93.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsPolyRep
import Definitions.hex_d8.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsTorusWeightMaximizingWeightedSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.AlgWtHW
open GlobalTheory GlobalTheory.AlgWtHW GlobalTheory.AlgWtHW.MaxWeight

theorem GlobalTheory.AlgWtHW.MaxWeight.two_zpow_inj {a b : ℤ} (h : (2 : ℂ) ^ a = (2 : ℂ) ^ b) : a = b := by sorry
