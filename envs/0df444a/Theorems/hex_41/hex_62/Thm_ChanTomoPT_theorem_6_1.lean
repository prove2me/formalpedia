-- Prove2me | Theorems.hex_41.hex_62.Thm_ChanTomoPT_theorem_6_1
-- name    : ChanTomoPT.theorem_6_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T10:58:25.153295+00:00
-- url     : https://prove2.me/theorems/41627f72-dd03-52d5-831b-80856eab6509
-- title:
--   Theorem 6.1 (corrected: d2 ≥ 2) — boundary lower bound d1²/(2·10¹⁹ε) for error ε/3966000
-- statement:
--   Let $d_1,d_2,r$ be positive integers with $d_1\le rd_2\le\frac43d_1$, $d_2\ge2$. Suppose $\varepsilon\le1/39660$ and $rd_1d_2\ge7\cdot10^{25}$. Then tomography of an unknown $\mathcal E\in\mathbf{QChan}^r_{d_1,d_2}$ to within Choi trace norm or diamond norm error $\varepsilon/3966000$ with probability at least $2/3$ uses at least $\frac1{2\cdot10^{19}}\cdot\frac{d_1^2}{\varepsilon}$ queries.
--
--   Differences from the source:
--   - correction: positive integers d1, d2, r → d2 ≥ 2; reason: for d2 = 1 the class QChan^r_{d1,1} is the single channel ρ ↦ tr ρ, learned with 0 queries; counterexample d2 = 1, r = d1 ≥ 9·10¹² (then r d1 d2 = d1² ≥ 7·10²⁵); the proof of Theorem 6.2 calls d2 = 1 trivial and every packing net assumes d2 > 1 (pp. 37-64)
--   - encoding: tomography algorithm using n queries → SeqTomography: any sequential tester (Definition 2.11, arbitrary outcome type) with arbitrary linear maps as estimates; reason: covers every adaptive coherent algorithm, as the page does
-- source:
--   K. Chen, F. Girardi, A. Oufkir, N. Yu, Z. Zhang, Quantum channel tomography: optimal bounds and a Heisenberg-to-classical phase transition, arXiv:2604.17369v2, Theorem 6.1, p. 63

import Mathlib
import Definitions.hex_4d.hex_59.Def_ChanTomoPT_Tester

open Matrix MeasureTheory
open scoped ComplexOrder

namespace ChanTomoPT

/-- **Theorem 6.1** (corrected: `d2 ≥ 2`; arXiv:2604.17369v2, Theorem 6.1, p. 63). Let `d1, d2, r`
be positive integers with `d1 ≤ r d2 ≤ (4/3) d1`. Suppose `ε ≤ 1/39660` and `r d1 d2 ≥ 7 · 10²⁵`.
Then tomography of an unknown channel `E ∈ QChan^r_{d1,d2}` to within Choi trace norm or diamond
norm error `ε / 3966000` with probability at least `2/3` uses at least `d1² / (2 · 10¹⁹ ε)`
queries to `E`.

Correction: `d2 ≥ 2` (for `d2 = 1` the class is the single channel `ρ ↦ tr ρ`, learned with `0`
queries). Tomography is by any sequential tester (Definition 2.11) with arbitrary estimates; both
norms are stated. -/
theorem theorem_6_1 (d1 d2 r : ℕ) (hd2 : 2 ≤ d2) (hlo : d1 ≤ r * d2) (hhi : 3 * (r * d2) ≤ 4 * d1)
    (ε : ℝ) (hε : ε ≤ 1 / 39660) (hN : (7 * 10 ^ 25 : ℝ) ≤ r * d1 * d2) :
    (∀ n : ℕ, SeqTomography (QChan r d1 d2) (fun F E => choiDist F E) (ε / 3966000) n →
      1 / (2 * 10 ^ 19) * (d1 : ℝ) ^ 2 / ε ≤ n) ∧
    (∀ n : ℕ, SeqTomography (QChan r d1 d2) (fun F E => diamondDist F E) (ε / 3966000) n →
      1 / (2 * 10 ^ 19) * (d1 : ℝ) ^ 2 / ε ≤ n) := by sorry

end ChanTomoPT
