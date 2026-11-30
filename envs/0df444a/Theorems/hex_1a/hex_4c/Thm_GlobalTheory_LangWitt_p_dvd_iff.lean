-- Prove2me | Theorems.hex_1a.hex_4c.Thm_GlobalTheory_LangWitt_p_dvd_iff
-- name    : GlobalTheory.LangWitt.p_dvd_iff
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T16:17:18.408248+00:00
-- url     : https://prove2.me/theorems/1a4c9e53-b029-5286-ae90-48617431469e
-- title:
--   Lang Witt: p dvd iff
-- statement:
--   The Lang Witt construction uses the p dvd iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsFrobEqMulField.lean#L69-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsFrobEqMulField.lean#L69-L70

import Mathlib
import Definitions.hex_be.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ColMeas
import Definitions.hex_83.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LangXRoot
import Definitions.hex_6c.hex_48.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsFrobEqMulField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Col PowerSeries
open GlobalTheory GlobalTheory.LangWitt
open Matrix
variable {p : ℕ} [hp : Fact p.Prime] {k : Type} [Field k] [CharP k p]
local notation "𝕎" => WittVector p
variable [IsAlgClosed k]

theorem GlobalTheory.LangWitt.p_dvd_iff (x : 𝕎 k) : (p : 𝕎 k) ∣ x ↔ WittVector.constantCoeff x = 0 := by sorry
