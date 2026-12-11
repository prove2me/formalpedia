-- Prove2me | Theorems.hex_12.hex_a9.Thm_HarrowThesis_QuantumTypes_eq_6_4
-- name    : HarrowThesis.QuantumTypes.eq_6_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T13:14:56.481395+00:00
-- url     : https://prove2.me/theorems/12a936c1-8c04-5450-a362-13879587bad3
-- title:
--   Eq. (6.4): $(n+1)^{-d}\exp(nH(\bar t))\le|T_t|=\binom nt\le\exp(nH(\bar t))$
-- statement:
--   For every $n\ge1$ and every type $t\in\mathcal T^n_d$ ($t_j\ge0$, $\sum_jt_j=n$), the type class $T_t=\{x^n\in[d]^n:t(x^n)=t\}$ satisfies
--   $$(n+1)^{-d}\exp(nH(\bar t))\le|T_t|=\binom nt\le\exp(nH(\bar t)),$$
--   where $\bar t=t/n$, $\binom nt=n!/(t_1!\cdots t_d!)$, $H$ is the Shannon entropy and $\exp$ is base 2.
--
--   Differences from the source:
--   - encoding: n ≥ 1 implicit (t̄ = t/n, λ̄ = λ/n) → hypothesis 0 < n; reason: the normalized type/diagram is undefined at n = 0; excludes only that undefined case
-- source:
--   Harrow, Applications of coherent classical communication and the Schur transform to quantum information theory, arXiv:quant-ph/0512255v1, Eq. (6.4), p. 126

import Mathlib
import Definitions.hex_85.hex_71.Def_HarrowThesis_QuantumTypes_Basic

noncomputable section

open scoped Matrix

namespace HarrowThesis.QuantumTypes

/-- Harrow, arXiv:quant-ph/0512255v1, Eq. (6.4), p. 126 (§6.1): for every type `t ∈ T^n_d`
(`t_j ≥ 0`, `Σ_j t_j = n`, `n ≥ 1`), the type class `T_t` has `|T_t| = (n choose t)` elements and
`(n + 1)^{−d} exp(nH(t̄)) ≤ |T_t| ≤ exp(nH(t̄))`, with `t̄ = t/n` and `exp` base 2. -/
theorem eq_6_4 {d n : ℕ} (hn : 0 < n) (t : Fin d → ℕ) (ht : IsType d n t) :
    ((n + 1 : ℝ) ^ d)⁻¹ * (2 : ℝ) ^ ((n : ℝ) * shannonEntropy (typeFrac n t)) ≤
        ((typeClass n t).card : ℝ) ∧
      (typeClass n t).card = Nat.multinomial Finset.univ t ∧
      ((typeClass n t).card : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * shannonEntropy (typeFrac n t)) := by sorry

end HarrowThesis.QuantumTypes
