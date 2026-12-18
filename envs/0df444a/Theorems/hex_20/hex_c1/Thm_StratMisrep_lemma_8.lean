-- Prove2me | Theorems.hex_20.hex_c1.Thm_StratMisrep_lemma_8
-- name    : StratMisrep.lemma_8
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:54:42.237491+00:00
-- url     : https://prove2.me/theorems/20c1330f-184e-502b-9d9c-ec62466249f7
-- title:
--   Lemma 8 — total utility of the IC winner-take-all contest is at most $1-1/e+\epsilon$ for large $n$
-- statement:
--   Let $k = 1$ and assume Assumption 1. For every $\epsilon > 0$ there is $N_0 \ge 1$ such that for every $n \ge N_0$, $n \cdot E_{\theta\sim F}[U_{E,n}(\theta)] \le 1 - 1/e + \epsilon$.
--
--   Differences from the source:
--   - reading: Lemma 8 stated without hypotheses → k = 1 and Assumption 1 as hypotheses; reason: the lemma is part of the proof of Theorem 3 (Appendix C), which assumes k = 1 and Assumption 1 ('throughout this section', p. 13)
--   - encoding: U_{E,n}, the utility of the IC implementation of Q_{E,n} with U(θ̲) = Q_{E,n}(θ̲) → formula (2) for Q_{E,n} with u̲ = Q_{E,n}(θ̲); reason: by Proposition 2 that utility is unique and given by formula (2)
--   - encoding: Assumption 1: f(θ) ∈ [β̲₁, β̄₁] and f′(θ) ≥ −β₂ on [θ̲, θ̄] → Assumption1 D β̲₁ β̄₁ β₂: positive constants, the density bounds at every θ ∈ Θ, and a derivative of f within Θ at every θ ∈ Θ that is ≥ −β₂; reason: the derivative of f on the closed interval is one-sided at the endpoints
-- source:
--   Li, Qiu, Allocating Resources under Strategic Misrepresentation, arXiv:2603.04173v1, Lemma 8, p. 34

import Mathlib
import Definitions.hex_64.hex_90.Def_StratMisrep_UEn
import Definitions.hex_5f.hex_d5.Def_StratMisrep_Assumption1

namespace StratMisrep

open MeasureTheory

/-- **Lemma 8** (arXiv:2603.04173v1, Lemma 8, p. 34). Let `k = 1` and assume Assumption 1 (the
setting of Appendix C). For every `ϵ > 0` there is `N₀ ≥ 1` such that for every `n ≥ N₀`,
`n · E_{θ∼F}[U_{E,n}(θ)] ≤ 1 − 1/e + ϵ`. -/
theorem lemma_8 (D : CHMSPricing.SpmMatroid.ValueDist) (η : ℝ) (hη : 0 < η) (b1lo b1hi b2 : ℝ)
    (hA : Assumption1 D b1lo b1hi b2) :
    ∀ ε > 0, ∃ N0 : ℕ, 1 ≤ N0 ∧ ∀ n ≥ N0,
      (n : ℝ) * ∫ θ, UEn D η n θ ∂D.law ≤ 1 - Real.exp (-1) + ε := by sorry

end StratMisrep
