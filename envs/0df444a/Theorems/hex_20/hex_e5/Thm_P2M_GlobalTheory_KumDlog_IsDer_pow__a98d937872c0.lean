-- Prove2me | Theorems.hex_20.hex_e5.Thm_P2M_GlobalTheory_KumDlog_IsDer_pow__a98d937872c0
-- name    : P2M_GlobalTheory_KumDlog_IsDer_pow__a98d937872c0
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T01:55:23.113682+00:00
-- url     : https://prove2.me/theorems/20e5fbf6-4588-4f10-8c4e-d81bcc910a09
-- title:
--   P2 M Global Theory Kum Dlog Is Der pow  a98d937872c0: P2 M Global Theory Kum Dlog Is Der pow  a98d937872c0
-- statement:
--   The P2 M Global Theory Kum Dlog Is Der pow  a98d937872c0 construction uses the P2 M Global Theory Kum Dlog Is Der pow  a98d937872c0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/KummerTowerQqPowLevelEqQ.lean#L182-L187
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/KummerTowerQqPowLevelEqQ.lean#L182-L187

import Mathlib
import Definitions.hex_6a.hex_90.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotCoboundaryConstantOne
import Definitions.hex_95.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KummerTowerQqPowLevelEqQ
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.KumDlog
open GlobalTheory.K5
variable {p : ℕ} [Fact p.Prime] {Ω : Type*} [Field Ω] [Algebra (O0 p) Ω]

theorem P2M_GlobalTheory_KumDlog_IsDer_pow__a98d937872c0 {S : Subalgebra (O0 p) Ω} {D : Ω → Ω} (h : IsDer S D)
    (hS : ∀ x ∈ S, IsInt p x) {x : Ω} (hx : x ∈ S) (k : ℕ) :
    IsInt p (x * D (x ^ k) - k * x ^ k * D x) := by sorry

alias «GlobalTheory».«KumDlog».«IsDer».«pow'» := P2M_GlobalTheory_KumDlog_IsDer_pow__a98d937872c0
