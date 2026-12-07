-- Prove2me | Theorems.hex_2a.hex_d9.Thm_GlobalTheory_LieIndex_multilinear_mem_span
-- name    : GlobalTheory.LieIndex.multilinear_mem_span
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T17:07:53.215104+00:00
-- url     : https://prove2.me/theorems/2ad99c55-03ad-5858-b423-aad707603a2c
-- title:
--   Lie Index: multilinear mem span
-- statement:
--   The Lie Index construction uses the multilinear mem span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MultilinearMemSpan.lean#L13-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MultilinearMemSpan.lean#L13-L24

import Mathlib
import Definitions.hex_41.hex_3d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointShiftSt
import Definitions.hex_c8.hex_82.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicEmbeddingValuationNorm
import Definitions.hex_24.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MultilinearMemSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.FlatCM
open GlobalTheory GlobalTheory.LieIndex

theorem GlobalTheory.LieIndex.multilinear_mem_span {R M N : Type} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    {n : ℕ} (f : MultilinearMap R (fun _ : Fin n => M) N) {S : Set M} {w : Fin n → M}
    (hw : ∀ k, w k ∈ Submodule.span R S) :
    f w ∈ Submodule.span R {z | ∃ y : Fin n → M, (∀ k, y k ∈ S) ∧ z = f y} := by sorry
