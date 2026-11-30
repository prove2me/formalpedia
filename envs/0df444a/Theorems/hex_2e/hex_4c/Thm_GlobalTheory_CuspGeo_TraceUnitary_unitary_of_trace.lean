-- Prove2me | Theorems.hex_2e.hex_4c.Thm_GlobalTheory_CuspGeo_TraceUnitary_unitary_of_trace
-- name    : GlobalTheory.CuspGeo.TraceUnitary.unitary_of_trace
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T01:38:46.137507+00:00
-- url     : https://prove2.me/theorems/2e4c68e4-b534-57e7-9d98-5eb888826d12
-- title:
--   Trace Unitary: unitary of trace
-- statement:
--   The Trace Unitary construction uses the unitary of trace property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/UnitaryOfPreservesHermitianTraceFormIntegralBasi.lean#L52-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/UnitaryOfPreservesHermitianTraceFormIntegralBasi.lean#L52-L77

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

theorem GlobalTheory.CuspGeo.TraceUnitary.unitary_of_trace (σ : E →+* E) (J M : Matrix (Fin n) (Fin n) E) {N : ℕ} (e : Fin N → Fin n → E)
    (hs : Submodule.span ℚ (Set.range e) = ⊤)
    (h : ∀ i j, trBil σ J (M *ᵥ e i) (M *ᵥ e j) = trBil σ J (e i) (e j)) :
    Formalism.UG.cT σ M * J * M = J := by sorry
