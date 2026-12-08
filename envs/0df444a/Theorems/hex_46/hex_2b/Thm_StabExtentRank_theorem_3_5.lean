-- Prove2me | Theorems.hex_46.hex_2b.Thm_StabExtentRank_theorem_3_5
-- name    : StabExtentRank.theorem_3_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:44:01.175829+00:00
-- url     : https://prove2.me/theorems/462b9c26-757a-59e3-81f6-8766e2ed8128
-- title:
--   Theorem 3.5 — finite stabilizer rank–extent bound
-- statement:
--   Let $|v\rangle\in\mathcal H_n$ with stabilizer rank $\chi(|v\rangle)\le k$. If $k\ge2$, then for every integer $2\le r\le k$,
--   $$\xi(|v\rangle)\le(2k)^{4r}\big(2^{\lfloor k/r\rfloor+1}-1\big)\,\||v\rangle\|^2.\tag{3.4}$$
--   For every $k\ge1$, also $\xi(|v\rangle)\le(2^k-1)\,\||v\rangle\|^2$.
--
--   Optimizing $r$ gives the uniform bound of Corollary 3.6.
--
--   Differences from the source:
--   - encoding: ⌊k/r⌋ → natural-number division k / r; reason: same value for natural k, r ≥ 1
-- source:
--   Sinha and Lovitz, Improved bounds on stabilizer extent and Clifford rank, arXiv:2610.06819v1, Theorem 3.5, p. 13

import Mathlib
import Definitions.hex_93.hex_34.Def_StabilizerRank
import Definitions.hex_9d.hex_66.Def_StabExtentRank_Norms

open Matrix StabilizerRank
open scoped ComplexConjugate

namespace StabExtentRank

/-- Theorem 3.5 (Finite stabilizer rank–extent bound; arXiv:2610.06819v1, p. 13). If
`χ(v) ≤ k`, then for `k ≥ 2` and every `2 ≤ r ≤ k`,
`ξ(v) ≤ (2k)^{4r} (2^{⌊k/r⌋+1} - 1) ‖v‖²` (eq. (3.4)); and for all `k ≥ 1`,
`ξ(v) ≤ (2^k - 1) ‖v‖²`. -/
theorem theorem_3_5 (n k : ℕ) (v : QState n) (hv : stabRank v ≤ k) :
    (2 ≤ k → ∀ r : ℕ, 2 ≤ r → r ≤ k →
      extent v ≤ (2 * (k : ℝ)) ^ (4 * r) * ((2 : ℝ) ^ (k / r + 1) - 1) * normSq v) ∧
    (1 ≤ k → extent v ≤ ((2 : ℝ) ^ k - 1) * normSq v) := by sorry

end StabExtentRank
