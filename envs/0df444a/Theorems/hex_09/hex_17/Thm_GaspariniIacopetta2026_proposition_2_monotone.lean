-- Prove2me | Theorems.hex_09.hex_17.Thm_GaspariniIacopetta2026_proposition_2_monotone
-- name    : GaspariniIacopetta2026.proposition_2_monotone
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T00:05:38.815286+00:00
-- url     : https://prove2.me/theorems/09170eba-f897-58f4-a7ce-aaaaf27e9662
-- title:
--   Proposition 2, part 5: a rarer round gets a strictly smaller optimal error
-- statement:
--   At an optimal allocation under the budget sum_t x_t <= Lambda, two rounds with equal cost coefficients and q_t < q_s satisfy eta_t < eta_s.
-- source:
--   A. Gasparini, D. Iacopetta, Classical checkpoints in quantum reasoning: tight bounds on restart cost and reliability, arXiv:2612.07470 (2026), Proposition 2, part 5, Appendix A

import Definitions.hex_5b.hex_07.Def_GaspariniIacopetta2026_Defs
import Mathlib

namespace GaspariniIacopetta2026

open Finset

theorem proposition_2_monotone {T : ℕ} (al Λ : ℝ) (a q ηopt : Fin T → ℝ) (hal : 0 < al)
    (hΛ : 0 < Λ) (ha : ∀ t, 0 < a t) (hq : ∀ t, 0 < q t)
    (hopt : IsMinOn (guaranteedCost al a q)
      {η | (∀ t, 0 < η t ∧ η t < q t) ∧ ∑ t, logShare (q t) (η t) ≤ Λ} ηopt)
    (hmem : (∀ t, 0 < ηopt t ∧ ηopt t < q t) ∧ ∑ t, logShare (q t) (ηopt t) ≤ Λ)
    (s t : Fin T) (hast : a s = a t) (hqst : q t < q s) :
    ηopt t < ηopt s := by
  sorry

end GaspariniIacopetta2026
