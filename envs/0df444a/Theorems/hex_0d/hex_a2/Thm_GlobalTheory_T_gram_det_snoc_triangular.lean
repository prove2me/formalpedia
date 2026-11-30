-- Prove2me | Theorems.hex_0d.hex_a2.Thm_GlobalTheory_T_gram_det_snoc_triangular
-- name    : GlobalTheory.T.gram_det_snoc_triangular
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T01:26:34.553512+00:00
-- url     : https://prove2.me/theorems/0da24e97-a3bd-4ae7-b7b5-c43682aa873b
-- title:
--   T: gram det snoc triangular
-- statement:
--   The T construction uses the gram det snoc triangular property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GramDetSnocTriangularStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GramDetSnocTriangularStatement.lean#L7-L8

import Mathlib
import Definitions.hex_82.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GramDetSnocTriangular
import Mathlib
import Definitions.hex_60.hex_dd.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_ConjSymm
import Definitions.hex_b7.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GramDetSnocTriangularStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.GeometryOfNumbersTheory
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.gram_det_snoc_triangular : ∀ {K : Type} [Field K] {V : Type} [AddCommGroup V] [Module K V] (h : HermFam K V) (σ : K →+* ℂ) {i : ℕ} (e : Fin (i + 1) → V) (d : Fin i → K) (c : Fin (i + 1) → K), (h.gram σ (Fin.snoc (fun j => d j • e j.castSucc) (∑ k, c k • e k))).det.re = (∏ j, ‖σ (d j)‖ ^ 2) * ‖σ (c (Fin.last i))‖ ^ 2 * (h.gram σ e).det.re := by sorry
