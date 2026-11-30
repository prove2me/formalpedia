-- Prove2me | Theorems.hex_0b.hex_4f.Thm_GlobalTheory_CycSpanFin_pow_mem_ext
-- name    : GlobalTheory.CycSpanFin.pow_mem_ext
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T21:32:31.965287+00:00
-- url     : https://prove2.me/theorems/0b4f75ca-24ed-4dec-ae6e-b721dbe9cd65
-- title:
--   Cyc Span Fin: pow mem ext
-- statement:
--   The Cyc Span Fin construction uses the pow mem ext property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteDimensionalSpanAdjoin.lean#L56-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteDimensionalSpanAdjoin.lean#L56-L58

import Mathlib
import Definitions.hex_b3.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDimensionalSpanAdjoin
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
noncomputable section
open Polynomial
open GlobalTheory GlobalTheory.CycSpanFin
variable {V : Type} [AddCommGroup V] [Module ℂ V]

theorem GlobalTheory.CycSpanFin.pow_mem_ext (T : Module.End ℂ V) {d k : ℕ} (hk : k ≤ d) {N : Submodule ℂ V} {v : V} (hv : v ∈ N) :
    (T ^ k) v ∈ ext T d N := by sorry
