-- Prove2me | Theorems.hex_44.hex_64.Thm_GlobalTheory_K5_QRoot_uniq
-- name    : GlobalTheory.K5.QRoot.uniq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T11:46:54.357835+00:00
-- url     : https://prove2.me/theorems/44649713-efe0-5b50-bbb8-32564fdcb23a
-- title:
--   QRoot: uniq
-- statement:
--   The QRoot construction uses the uniq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsReparametrizationByTowerParameter.lean#L189-L199
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsReparametrizationByTowerParameter.lean#L189-L199

import Mathlib
import Definitions.hex_cb.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ApplyEqOfMemAdjoin
import Definitions.hex_1e.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsTopWTopWOfExists
import Definitions.hex_28.hex_33.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsReparametrizationByTowerParameter
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial
open GlobalTheory GlobalTheory.K5 GlobalTheory.K5.QRoot
variable (p : ℕ) [hp : Fact p.Prime] (n : ℕ)

theorem GlobalTheory.K5.QRoot.uniq (c : ℕ → O0 p) (h : ∑ j ∈ Finset.range (p ^ n), vO p n (c j) * qO p ^ j = 0) (j : ℕ) (hj : j < p ^ n) :
    c j = 0 := by sorry
