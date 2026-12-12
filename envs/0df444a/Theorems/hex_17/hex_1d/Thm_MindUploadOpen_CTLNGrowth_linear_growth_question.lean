-- Prove2me | Theorems.hex_17.hex_1d.Thm_MindUploadOpen_CTLNGrowth_linear_growth_question
-- name    : MindUploadOpen.CTLNGrowth.linear_growth_question
-- status  : Open
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T22:45:04.572905+00:00
-- url     : https://prove2.me/theorems/171db8a0-4149-5321-801e-931702875c90
-- title:
--   Open problem — does the admissible inhibition ratio grow linearly?
-- statement:
--   This is the affirmative proposition asking whether there exist a positive constant c and N≥3 such that q*(n)≥cn for all n≥N. Together with the known linear upper bound this would be Θ(n) growth. Section 5 of the source poses the growth rate as open and does not assert linear growth is true; proving or refuting this proposition is the goal.
-- source:
--   Weida Liu, Unbounded Parameter Thresholds for Non-Clique Stable Fixed Points in Combinatorial Threshold-Linear Networks, arXiv:2612.00072v1 (30 Nov 2026), Sections 1-2 and Section 5 Discussion and Open Questions. https://arxiv.org/html/2612.00072v1 Section 5 explicitly asks whether q*(n)=Θ(n). This is the affirmative proposition corresponding to that question, not an assertion that the author conjectures it true.

import Definitions.hex_cc.hex_be.Def_MOP_CTLNGrowth

namespace MindUploadOpen.CTLNGrowth
theorem linear_growth_question :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, 3 ≤ N ∧
      ∀ n : ℕ, N ≤ n → c * (n : ℝ) ≤ threshold n := by sorry
end MindUploadOpen.CTLNGrowth
