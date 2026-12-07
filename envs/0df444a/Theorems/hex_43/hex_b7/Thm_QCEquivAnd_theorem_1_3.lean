-- Prove2me | Theorems.hex_43.hex_b7.Thm_QCEquivAnd_theorem_1_3
-- name    : QCEquivAnd.theorem_1_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:13:42.059022+00:00
-- url     : https://prove2.me/theorems/43b7fd49-6454-52e0-9053-d94b9574656d
-- title:
--   Theorem 1.3 — $\log\tilde\gamma_2(f\circ\mathrm{And}_2)=\Omega((\log\mathrm{spar}(f)/\log n)^{1/3})$
-- statement:
--   There are absolute constants $c>0$ and $C\ge0$ such that for every $n\ge2$ and every Boolean $f:\{0,1\}^n\to\{0,1\}$ that is not identically $0$,
--   $$\log_2\tilde\gamma_2(f\circ\mathrm{And}_2)\ \ge\ c\Bigl(\frac{\log_2\mathrm{spar}(f)}{\log_2 n}\Bigr)^{1/3}-C.$$
--
--   This is the paper's main technical result: large sparsity of $f$ lifts to a large approximate $\gamma_2$ norm, hence to large bounded-error quantum communication, of $f\circ\mathrm{And}_2$.
--
--   Differences from the source:
--   - reading: Ω((log spar(f)/log n)^{1/3}) → ≥ c·(…)^{1/3} − C with absolute c > 0, C ≥ 0; reason: a purely multiplicative reading fails: f ≡ 1 has spar(f) = 1 and γ~2(f∘And2) ≤ 2/3 (take A = (2/3)·J), so log γ~2 < 0 = c·0; asymptotic notation allows an additive constant
--   - encoding: every total Boolean f, every n → f not identically 0, n ≥ 2; reason: log spar(0) = log 0 and log 1 = 0 in the denominator are undefined
--   - encoding: log → Real.logb 2; reason: any fixed base changes only the absolute constants
--   - encoding: γ~2 as a minimum → gamma2Approx, an infimum over a nonempty set bounded below; reason: the minimum is attained
-- source:
--   S. K. Bhattacharya, F. Byramji, A. Chattopadhyay, Y. Dahiya, S. Lovett, Quantum–Classical Equivalence for And-Functions, arXiv:2606.03249v1, p. 4, Theorem 1.3 (restated and proved on pp. 15–16)

import Mathlib
import Definitions.hex_7c.hex_7f.Def_QCEquivAnd_Gamma2

namespace QCEquivAnd

/-- Theorem 1.3 (arXiv:2606.03249v1, p. 4): `log γ~2(f ∘ And2) = Ω((log spar(f) / log n)^{1/3})`.
There are absolute constants `c > 0` and `C ≥ 0` such that for every `n ≥ 2` and every Boolean
`f : {0,1}^n → {0,1}` that is not identically `0`,
`log₂ γ~2(f ∘ And2) ≥ c (log₂ spar(f) / log₂ n)^{1/3} − C`. -/
theorem theorem_1_3 :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ n : ℕ, 2 ≤ n → ∀ f : Cube (Fin n) → Bool, (∃ x, f x = true) →
      c * (Real.logb 2 (spar f : ℝ) / Real.logb 2 (n : ℝ)) ^ ((1 : ℝ) / 3) - C ≤
        Real.logb 2 (gamma2Approx (andFun f)) := by sorry

end QCEquivAnd
