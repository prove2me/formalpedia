-- Prove2me | Theorems.hex_41.hex_4a.Thm_MultiAccessLogspace_Halting_theorem_4_1_threshold
-- name    : MultiAccessLogspace.Halting.theorem_4_1_threshold
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T15:46:25.805066+00:00
-- url     : https://prove2.me/theorems/414abef6-cb66-45d9-aed7-f382a95fe4e9
-- title:
--   MAJSAT threshold test $2^{n+2}S\ge(2^{n+1}-1)N$ is correct
-- statement:
--   This is the correctness of the decision rule in the proof of Theorem 4.1 (the MAJSAT algorithm).
--
--   Let $n\ge 1$ be the number of variables, let $c=|\varphi^{-1}(1)|$ be the number of satisfying assignments, and let $N\ge1$ and $S$ be the numbers of samples and of satisfying samples. Suppose the empirical frequency is accurate:
--
--   $$
--   \Bigl|\frac SN-\frac{c}{2^n}\Bigr|\le 2^{-(n+2)}.
--   $$
--
--   Then the threshold test $2^{n+2}S\ge(2^{n+1}-1)N$ decides MAJSAT:
--
--   1. if $c\ge 2^{n-1}$ (so $\varphi\in\mathrm{MAJSAT}$), then $2^{n+2}S\ge(2^{n+1}-1)N$, so the algorithm accepts;
--   2. if $c\le 2^{n-1}-1$ (so $\varphi\notin\mathrm{MAJSAT}$), then $2^{n+2}S<(2^{n+1}-1)N$, so the algorithm rejects.
--
--   In the source, Hoeffding's inequality makes the accuracy event likely once $N\ge 2^{3n}$, and this deterministic step turns it into a correct verdict.
--
--   **Formalization Note** The quantities are natural numbers; subtraction $2^{n+1}-1$ and $2^{n-1}-1$ is truncated, which is harmless because $n\ge1$. The accuracy hypothesis is stated with the closed bound $\le$, i.e. the complement of the source's bad event $>$.
-- source:
--   Hoza, Multi-Access Randomness Saves Space, Even for Halting Algorithms (STOC 2027 submission #92), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/92.pdf, Section 4, proof of Theorem 4.1, 'Correctness' (PDF p. 8): the two bullet points following Hoeffding's inequality

import Mathlib

namespace MultiAccessLogspace.Halting

theorem theorem_4_1_threshold (n S N c : ℕ) (hn : 1 ≤ n) (hN : 0 < N)
    (hdev : |(S : ℝ) / N - (c : ℝ) / 2 ^ n| ≤ (2 : ℝ)⁻¹ ^ (n + 2)) :
    (2 ^ (n - 1) ≤ c → (2 ^ (n + 1) - 1) * N ≤ 2 ^ (n + 2) * S) ∧
    (c ≤ 2 ^ (n - 1) - 1 → 2 ^ (n + 2) * S < (2 ^ (n + 1) - 1) * N) := by sorry

end MultiAccessLogspace.Halting
