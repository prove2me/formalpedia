-- Prove2me | Theorems.hex_3b.hex_65.Thm_GlobalTheory_CuspGeo_TraceUnitary_span_eq_top
-- name    : GlobalTheory.CuspGeo.TraceUnitary.span_eq_top
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T01:38:33.858348+00:00
-- url     : https://prove2.me/theorems/3b654a95-10f8-5183-a0ee-ceb3c84c3044
-- title:
--   Trace Unitary: span eq top
-- statement:
--   The Trace Unitary construction uses the span eq top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/UnitaryOfPreservesHermitianTraceFormIntegralBasi.lean#L37-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/UnitaryOfPreservesHermitianTraceFormIntegralBasi.lean#L37-L50

import Mathlib
import Definitions.hex_e9.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsRealCoord
import Definitions.hex_0e.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnitaryOfPreservesHermitianTraceFormIntegralBasi
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix Formalism.MainNotions.S GlobalTheory.CuspGeo
open GlobalTheory GlobalTheory.CuspGeo GlobalTheory.CuspGeo.TraceUnitary
variable {E : Type} [Field E] [NumberField E] {n : ℕ}

theorem GlobalTheory.CuspGeo.TraceUnitary.span_eq_top {N : ℕ} (e : Fin N → Fin n → E)
    (h : ∀ u : Fin n → E, (∀ i, IsIntegral ℤ (u i)) → ∃ z : Fin N → ℤ, u = ∑ i, z i • e i) :
    Submodule.span ℚ (Set.range e) = ⊤ := by sorry
