-- Prove2me | Theorems.hex_28.hex_8f.Thm_ShortPathDequant_lemma_5_3
-- name    : ShortPathDequant.lemma_5_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:20:59.992982+00:00
-- url     : https://prove2.me/theorems/288f4c26-ec33-513a-bcea-8ae49bd461ec
-- title:
--   Search-ball volume $|B(x,r^{\mathrm{ns}}_\eta)|\le2^{h(q_\eta)n+o(n)}$
-- statement:
--   Fix $k\ge1$ and $\eta\in(0,1)$. For all sufficiently large $n$ and all $x\in\{-1,1\}^n$, the Hamming ball of radius $r^{\mathrm{ns}}_\eta=\lceil q_\eta n+2n^{2/3}\rceil$ satisfies
--   $$|B(x,r^{\mathrm{ns}}_\eta)|\ \le\ 2^{h(q_\eta)n+o(n)},$$
--   where the $o(n)$ term depends only on $k$ and $\eta$.
--
--   The search around a successful point costs no more than the inverse of its success probability.
--
--   Differences from the source:
--   - encoding: o(n) / for all sufficiently large n → a function g with g(n)/n → 0 and a threshold n₀, both chosen before n and the instance (depending only on k and η); reason: the standard reading of the asymptotic notation; an instance-dependent o(n) would be meaningless
-- source:
--   Le Gall and Tamaki, Dequantizing Short-Path Quantum Algorithms, arXiv:2604.12131v1, Lemma 5.3, p. 25 (PDF 27)

import Mathlib
import Definitions.hex_dc.hex_01.Def_ShortPathDequant_Basic
import Definitions.hex_c5.hex_0b.Def_ShortPathDequant_Framework
import Definitions.hex_f3.hex_24.Def_ShortPathDequant_Homog

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace ShortPathDequant

/-- **Lemma 5.3** (Search-ball volume in the correlated-pair regime), arXiv:2604.12131v1,
p. 25 (PDF 27).

Fix `k ≥ 1` and `η ∈ (0, 1)`. There are `g = o(n)` and `n₀` such that for all `n ≥ n₀` and all
`x ∈ {−1, 1}^n`: `|B(x, r^ns_η)| ≤ 2^{h(q_η)n + g(n)}`. -/
theorem lemma_5_3 (k : ℕ) (hk : 1 ≤ k) (η : ℝ) (hη0 : 0 < η) (hη1 : η < 1) :
    ∃ g : ℕ → ℝ, IsLittleON g ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ x : Cube n,
      ((ball x (rNs k n η)).card : ℝ) ≤ 2 ^ (h (qEta k η) * n + g n) := by sorry

end ShortPathDequant
