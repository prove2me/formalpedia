-- Prove2me | Theorems.hex_36.hex_30.Thm_ShortPathDequant_lemma_5_2
-- name    : ShortPathDequant.lemma_5_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:21:28.781291+00:00
-- url     : https://prove2.me/theorems/3630b910-6149-54ee-bfa6-e444936b4136
-- title:
--   Correlated-pair successful set: $|S^{\mathrm{ns}}_\eta|\ge2^{h(q_\eta)n-o(n)}$
-- statement:
--   Fix $k\ge1$ and $\eta\in(0,1)$. For all sufficiently large $n$, every homogeneous degree-$k$ objective $H\not\equiv0$ on $\{-1,1\}^n$ and every optimum $x^*$,
--   $$|S^{\mathrm{ns}}_\eta|\ \ge\ 2^{h(q_\eta)n-o(n)},$$
--   where the $o(n)$ term depends only on $k$ and $\eta$.
--
--   This is the successful-set exponent $\kappa^{\mathrm{ns}}_\eta=h(q_\eta)$ of Theorem 3.3.
--
--   Differences from the source:
--   - encoding: o(n) / for all sufficiently large n → a function g with g(n)/n → 0 and a threshold n₀, both chosen before n and the instance (depending only on k and η); reason: the standard reading of the asymptotic notation; an instance-dependent o(n) would be meaningless
-- source:
--   Le Gall and Tamaki, Dequantizing Short-Path Quantum Algorithms, arXiv:2604.12131v1, Lemma 5.2, p. 25 (PDF 27)

import Mathlib
import Definitions.hex_dc.hex_01.Def_ShortPathDequant_Basic
import Definitions.hex_c5.hex_0b.Def_ShortPathDequant_Framework
import Definitions.hex_f3.hex_24.Def_ShortPathDequant_Homog

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace ShortPathDequant

/-- **Lemma 5.2** (Lower bound on the successful set in the correlated-pair regime),
arXiv:2604.12131v1, p. 25 (PDF 27).

Fix `k ≥ 1` and `η ∈ (0, 1)`. There are `g = o(n)` (depending only on `k, η`) and `n₀` such that
for all `n ≥ n₀`, every homogeneous degree-`k` objective `H ≢ 0` on `{−1, 1}^n` and every optimum
`x*`: `|S^ns_η| ≥ 2^{h(q_η)n − g(n)}`. -/
theorem lemma_5_2 (k : ℕ) (hk : 1 ≤ k) (η : ℝ) (hη0 : 0 < η) (hη1 : η < 1) :
    ∃ g : ℕ → ℝ, IsLittleON g ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ P : HomogPoly n k,
      (∃ x, P.eval x ≠ 0) → ∀ xstar : Cube n, P.eval xstar = Hmin P.eval →
        (2 : ℝ) ^ (h (qEta k η) * n - g n) ≤ (nsSuccessfulSet k P.eval η xstar).card := by sorry

end ShortPathDequant
