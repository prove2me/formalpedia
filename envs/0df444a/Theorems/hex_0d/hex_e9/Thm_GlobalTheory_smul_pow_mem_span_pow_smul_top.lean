-- Prove2me | Theorems.hex_0d.hex_e9.Thm_GlobalTheory_smul_pow_mem_span_pow_smul_top
-- name    : GlobalTheory.smul_pow_mem_span_pow_smul_top
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T13:08:14.209494+00:00
-- url     : https://prove2.me/theorems/0de91b2a-2487-512a-ae7a-7feebdd10900
-- title:
--   Global Theory: smul pow mem span pow smul top
-- statement:
--   The Global Theory construction uses the smul pow mem span pow smul top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SmulPowMemSpanPowSmulTop.lean#L6-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SmulPowMemSpanPowSmulTop.lean#L6-L13

import Mathlib
import Definitions.hex_11.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SmulPowMemSpanPowSmulTop
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped PowerSeries Pointwise
open GlobalTheory

theorem GlobalTheory.smul_pow_mem_span_pow_smul_top {O M : Type} [CommRing O] [AddCommGroup M] [Module O M]
    (l : O) (j n : ℕ) (x : M) (h : n ≤ j) :
    l ^ j • x ∈ (Ideal.span {l}) ^ n • (⊤ : Submodule O M) := by sorry
