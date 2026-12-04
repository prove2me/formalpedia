-- Prove2me | Theorems.hex_1f.hex_94.Thm_GlobalTheory_CongLevel_extE_inX
-- name    : GlobalTheory.CongLevel.extE_inX
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T10:13:40.683972+00:00
-- url     : https://prove2.me/theorems/1f94a0c2-de37-5667-9df6-972571a6c88f
-- title:
--   Cong Level: ext E in X
-- statement:
--   The Cong Level construction uses the ext E in X property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/MemParahoricOfTrivialReduction.lean#L80-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/MemParahoricOfTrivialReduction.lean#L80-L83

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

theorem GlobalTheory.CongLevel.extE_inX (κ : (Fin n → k) ≃ₗ[k] (Fin n → k)) (x : Fin n → k) :
    extE c κ (Loc.inX k n c x) = Loc.inX k n c (κ x) := by sorry
