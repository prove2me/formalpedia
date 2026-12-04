-- Prove2me | Theorems.hex_0a.hex_99.Thm_GlobalTheory_CongLevel_extE_apply
-- name    : GlobalTheory.CongLevel.extE_apply
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T10:13:27.341046+00:00
-- url     : https://prove2.me/theorems/0a99db0f-891f-54cc-8cb2-282e3ebd9853
-- title:
--   Cong Level: ext E apply
-- statement:
--   The Cong Level construction uses the ext E apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/MemParahoricOfTrivialReduction.lean#L60-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/MemParahoricOfTrivialReduction.lean#L60-L61

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_0a.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemParahoricOfTrivialReduction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
noncomputable section
open GlobalTheory GlobalTheory.CongLevel
variable {k : Type} [CommRing k] {n : ℕ} (c : ℕ)

theorem GlobalTheory.CongLevel.extE_apply (κ : (Fin n → k) ≃ₗ[k] (Fin n → k)) (v : Fin (n + c) → k) :
    extE c κ v = v + Loc.inX k n c (κ (resX c v) - resX c v) := by sorry
