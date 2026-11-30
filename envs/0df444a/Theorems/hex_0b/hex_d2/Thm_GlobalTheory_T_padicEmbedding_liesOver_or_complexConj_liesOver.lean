-- Prove2me | Theorems.hex_0b.hex_d2.Thm_GlobalTheory_T_padicEmbedding_liesOver_or_complexConj_liesOver
-- name    : GlobalTheory.T.padicEmbedding_liesOver_or_complexConj_liesOver
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T12:41:37.221015+00:00
-- url     : https://prove2.me/theorems/0bd28e3e-47c5-4322-af6b-a8df1ed50f11
-- title:
--   T: padic Embedding lies Over or complex Conj lies Over
-- statement:
--   The T construction uses the padic Embedding lies Over or complex Conj lies Over property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PadicEmbeddingLiesOverOrComplexConjLiesOverStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PadicEmbeddingLiesOverOrComplexConjLiesOverStatement.lean#L7-L8

import Mathlib
import Definitions.hex_6c.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PadicEmbeddingLiesOverOrComplexConjLiesOver
import Mathlib
import Definitions.hex_64.hex_99.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCyclotomicExtensionQI
import Definitions.hex_93.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PadicEmbeddingLiesOverOrComplexConjLiesOverStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.LKTrip
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.padicEmbedding_liesOver_or_complexConj_liesOver : ∀ (p : ℕ) [Fact p.Prime] (G : HTGroup p) (τ : G.F →+* PadicAlgCl p), LiesOver G.Kq G.u τ ∨ LiesOver G.Kq G.u (τ.comp (conjQ G.F).toRingHom) := by sorry
