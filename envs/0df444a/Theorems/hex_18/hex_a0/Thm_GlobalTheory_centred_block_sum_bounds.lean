-- Prove2me | Theorems.hex_18.hex_a0.Thm_GlobalTheory_centred_block_sum_bounds
-- name    : GlobalTheory.centred_block_sum_bounds
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T01:44:01.970011+00:00
-- url     : https://prove2.me/theorems/18a079d7-0385-41e7-b1f9-3fa02c5ec077
-- title:
--   Global Theory: centred block sum bounds
-- statement:
--   The Global Theory construction uses the centred block sum bounds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CentredBlockSumBounds.lean#L9-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CentredBlockSumBounds.lean#L9-L58

import Mathlib
import Definitions.hex_d7.hex_bf.Def_Formalism_DegreeFormula_PointDegree_PowSum
import Definitions.hex_c9.hex_07.Def_Formalism_DegreeFormula_PointDegree_PermExpInj
import Definitions.hex_ca.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CurveCl
import Definitions.hex_7c.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CentredBlockSumBounds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula GlobalTheory.FlagPoly
open GlobalTheory

theorem GlobalTheory.centred_block_sum_bounds (N j : ℕ) (u : Fin N → ℝ) (hj : j ≤ N) (hN : 0 < N)
    (hu : ∀ a b : Fin N, a ≤ b → u b ≤ u a) :
    0 ≤ (∑ i ∈ Finset.univ.filter (fun i : Fin N => (i : ℕ) < j), u i) - j * ((∑ i, u i) / N) ∧
    (∑ i ∈ Finset.univ.filter (fun i : Fin N => (i : ℕ) < j), u i) - j * ((∑ i, u i) / N)
      ≤ ∑ i, |u i| ∧ (N : ℝ) * |(∑ i, u i) / N| ≤ ∑ i, |u i| := by sorry
