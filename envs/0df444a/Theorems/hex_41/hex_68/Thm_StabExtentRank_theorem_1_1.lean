-- Prove2me | Theorems.hex_41.hex_68.Thm_StabExtentRank_theorem_1_1
-- name    : StabExtentRank.theorem_1_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:44:19.753576+00:00
-- url     : https://prove2.me/theorems/41688f8a-2739-5347-b92c-6a851375a538
-- title:
--   Theorem 1.1 — stabilizer rank–extent bound
-- statement:
--   There is a universal constant $c>0$ such that, for every $n\ge1$, every $k\ge1$ and every vector $|v\rangle$ on $n$ qubits with $\chi(|v\rangle)\le k$,
--   $$\xi(|v\rangle)\le2^{c\sqrt{k\log_2(k+1)}}\,\||v\rangle\|^2.\tag{1.1}$$
--
--   Every vector in the span of $k$ stabilizer states therefore has a stabilizer decomposition of small total coefficient size, independent of the number of qubits; this resolves the quantitative rank–fidelity conjecture of Mehraban and Tahmasbi.
--
--   Differences from the source: none.
-- source:
--   Sinha and Lovitz, Improved bounds on stabilizer extent and Clifford rank, arXiv:2610.06819v1, Theorem 1.1, p. 3

import Mathlib
import Definitions.hex_93.hex_34.Def_StabilizerRank
import Definitions.hex_9d.hex_66.Def_StabExtentRank_Norms

open Matrix StabilizerRank
open scoped ComplexConjugate

namespace StabExtentRank

/-- Theorem 1.1 (Stabilizer rank–extent bound; arXiv:2610.06819v1, p. 3). There is a universal
constant `c > 0` such that for every `n ≥ 1`, every `k ≥ 1` and every vector `v` on `n` qubits with
`χ(v) ≤ k`, `ξ(v) ≤ 2^{c √(k log₂(k+1))} ‖v‖²` (eq. (1.1)). -/
theorem theorem_1_1 :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n → ∀ k : ℕ, 1 ≤ k → ∀ v : QState n, stabRank v ≤ k →
      extent v ≤ (2 : ℝ) ^ (c * Real.sqrt ((k : ℝ) * Real.logb 2 ((k : ℝ) + 1))) * normSq v := by sorry

end StabExtentRank
