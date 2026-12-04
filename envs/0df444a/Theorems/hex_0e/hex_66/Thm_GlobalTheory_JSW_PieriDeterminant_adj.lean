-- Prove2me | Theorems.hex_0e.hex_66.Thm_GlobalTheory_JSW_PieriDeterminant_adj
-- name    : GlobalTheory.JSW.PieriDeterminant.adj
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T23:10:34.141327+00:00
-- url     : https://prove2.me/theorems/0e66eb92-3d48-5b4b-990e-833edef22f5e
-- title:
--   Pieri Determinant: adj
-- statement:
--   The Pieri Determinant construction uses the adj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EsymmMulSchurPolynomialJacobiTrudi.lean#L21-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EsymmMulSchurPolynomialJacobiTrudi.lean#L21-L36

import Mathlib
import Definitions.hex_f6.hex_35.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAddHaarMeasureVolumeLie
import Definitions.hex_67.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EsymmEqSumFilterPermStatement
import Definitions.hex_ab.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchurMulDetEqDetStatement
import Definitions.hex_b9.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EsymmMulSchurPolynomialJacobiTrudi
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical
open GlobalTheory GlobalTheory.JSW GlobalTheory.JSW.PieriDeterminant

theorem GlobalTheory.JSW.PieriDeterminant.adj {n : ℕ} (l : Fin n → ℕ) (hl : Antitone l) (J : Finset (Fin n)) :
    ∀ d : ℕ, ∀ a b : Fin n, (b : ℕ) = a + d + 1 → l a = l b → a ∉ J → b ∈ J →
      ∃ a' b' : Fin n, (b' : ℕ) = a' + 1 ∧ l a' = l b' ∧ a' ∉ J ∧ b' ∈ J := by sorry
