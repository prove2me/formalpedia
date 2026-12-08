-- Prove2me | Theorems.hex_1d.hex_c4.Thm_ChanTomoPT_theorem_6_3
-- name    : ChanTomoPT.theorem_6_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T10:58:25.278146+00:00
-- url     : https://prove2.me/theorems/1dc4d4f2-ac6d-53e6-b9b6-95277fa9a3c3
-- title:
--   Theorem 6.3 (corrected: d2 ≥ 2) — diamond lower bound (rd2−d1)²/(32·38404²ε²) for error ε/160
-- statement:
--   Let $d_1,d_2,r$ be positive integers with $d_1<rd_2\le2d_1$, $d_2\ge2$. Suppose $\varepsilon\le1/160$ and $rd_2-d_1\ge64\cdot38404^2$. Then tomography of an unknown $\mathcal E\in\mathbf{QChan}^r_{d_1,d_2}$ to within diamond norm error $\varepsilon/160$ with probability at least $2/3$ uses at least $\frac1{32\cdot38404^2}\cdot\frac{(rd_2-d_1)^2}{\varepsilon^2}$ queries.
--
--   Differences from the source:
--   - correction: positive integers d1, d2, r → d2 ≥ 2; reason: for d2 = 1 the class QChan^r_{d1,1} is the single channel ρ ↦ tr ρ, learned with 0 queries; counterexample d2 = 1, r = 2 d1 with d1 ≥ 64·38404² (then r d2 − d1 = d1); the proof of Theorem 6.2 calls d2 = 1 trivial and every packing net assumes d2 > 1 (pp. 37-64)
--   - encoding: tomography algorithm using n queries → SeqTomography: any sequential tester (Definition 2.11, arbitrary outcome type) with arbitrary linear maps as estimates; reason: covers every adaptive coherent algorithm, as the page does
-- source:
--   K. Chen, F. Girardi, A. Oufkir, N. Yu, Z. Zhang, Quantum channel tomography: optimal bounds and a Heisenberg-to-classical phase transition, arXiv:2604.17369v2, Theorem 6.3, p. 65

import Mathlib
import Definitions.hex_4d.hex_59.Def_ChanTomoPT_Tester

open Matrix MeasureTheory
open scoped ComplexOrder

namespace ChanTomoPT

/-- **Theorem 6.3** (corrected: `d2 ≥ 2`; arXiv:2604.17369v2, Theorem 6.3, p. 65). Let `d1, d2, r`
be positive integers with `d1 < r d2 ≤ 2 d1`. Suppose `ε ≤ 1/160` and `r d2 − d1 ≥ 64 · 38404²`.
Then tomography of an unknown channel `E ∈ QChan^r_{d1,d2}` to within diamond norm error `ε/160`
with probability at least `2/3` uses at least `(r d2 − d1)² / (32 · 38404² ε²)` queries to `E`.

Correction: `d2 ≥ 2` (for `d2 = 1` the class is the single channel `ρ ↦ tr ρ`). Tomography is by
any sequential tester (Definition 2.11) with arbitrary estimates. -/
theorem theorem_6_3 (d1 d2 r : ℕ) (hd2 : 2 ≤ d2) (hlo : d1 < r * d2) (hhi : r * d2 ≤ 2 * d1)
    (ε : ℝ) (hε : ε ≤ 1 / 160) (hgap : (64 * 38404 ^ 2 : ℝ) ≤ ((r * d2 : ℕ) : ℝ) - d1) :
    ∀ n : ℕ, SeqTomography (QChan r d1 d2) (fun F E => diamondDist F E) (ε / 160) n →
      1 / (32 * 38404 ^ 2) * ((((r * d2 : ℕ) : ℝ) - d1) ^ 2 / ε ^ 2) ≤ n := by sorry

end ChanTomoPT
