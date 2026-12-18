-- Prove2me | Theorems.hex_01.hex_40.Thm_ScreeningFrontiers_lemma_3
-- name    : ScreeningFrontiers.lemma_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:59:49.340256+00:00
-- url     : https://prove2.me/theorems/0140826b-44d9-5577-9908-ac023f27b117
-- title:
--   Lemma 3 — monotone optimal solution with binding local downward IC
-- statement:
--   In (Downward-IC) with full-support $\mu$ and redistributive $\lambda$, there is an optimal solution with monotone $a$ such that every local downward constraint $IC[(i+1)\to i]$ binds: $v(a_{i+1},t_{i+1})-p_{i+1}=v(a_i,t_{i+1})-p_i$.
--
--   Differences from the source:
--   - reading: "for any type distribution µ" → µ with full support (µᵢ > 0); reason: p. 25: "Without loss, suppose that µ has full support"
--   - encoding: allocation space A ⊂ ℝ compact → A compact and nonempty; reason: excludes only the empty allocation space
-- source:
--   Frank Yang, Screening Frontiers, arXiv:2602.20087v2, Lemma 3, p. 26

import Mathlib
import Definitions.hex_5e.hex_0e.Def_ScreeningFrontiers_DownwardICProgram

open Set

namespace ScreeningFrontiers

/-- **Lemma 3** (arXiv:2602.20087v2, Lemma 3, p. 26). For any type distribution `µ` and any
redistributive welfare weights `λ`, there exists an optimal solution to (Downward-IC) with
monotone `a` and binding `IC[(i+1) → i]` for all `i`:
`v(a_{i+1}, t_{i+1}) − p_{i+1} = v(aᵢ, t_{i+1}) − pᵢ`. -/
theorem lemma_3 {n : ℕ} (v : ℝ → ℝ → ℝ) (A : Set ℝ) (t μ lam : Fin n → ℝ)
    (hS : IsFiniteProgramSetting v A t μ lam) :
    ∃ a p : Fin n → ℝ, IsProgOptimal v A t μ lam a p ∧ Monotone a ∧
      ∀ i j : Fin n, (j : ℕ) = i + 1 →
        v (a j) (t j) - p j = v (a i) (t j) - p i := by sorry

end ScreeningFrontiers
