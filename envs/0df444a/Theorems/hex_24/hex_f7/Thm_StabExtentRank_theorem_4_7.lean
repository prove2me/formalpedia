-- Prove2me | Theorems.hex_24.hex_f7.Thm_StabExtentRank_theorem_4_7
-- name    : StabExtentRank.theorem_4_7
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:44:52.791926+00:00
-- url     : https://prove2.me/theorems/24f7407f-6888-574c-b0fa-6728d3857c61
-- title:
--   Theorem 4.7 — finite Clifford rank–norm bound
-- statement:
--   Let $A$ be an operator on $n$ qubits (not necessarily unitary) with $\chi_C(A)\le k$. For $k\ge2$ and every integer $2\le r\le k$,
--   $$\Lambda_C(A)^2\le(2k)^{4r}\,\frac{4^{\lfloor k/r\rfloor+1}-1}{3}\,2^{-n}\|A\|_F^2.\tag{4.8}$$
--   For every $k\ge1$, also
--   $$\Lambda_C(A)^2\le\frac{4^k-1}{3}\,2^{-n}\|A\|_F^2.\tag{4.9}$$
--
--   Optimizing $r$ gives Corollary 4.9.
--
--   Differences from the source:
--   - encoding: ⌊k/r⌋ → natural-number division k / r; reason: same value
-- source:
--   Sinha and Lovitz, Improved bounds on stabilizer extent and Clifford rank, arXiv:2610.06819v1, Theorem 4.7, p. 17

import Mathlib
import Definitions.hex_93.hex_34.Def_StabilizerRank
import Definitions.hex_28.hex_73.Def_StabExtentRank_Basic
import Definitions.hex_9d.hex_66.Def_StabExtentRank_Norms

open Matrix StabilizerRank
open scoped ComplexConjugate

namespace StabExtentRank

/-- Theorem 4.7 (Finite rank–norm bound; arXiv:2610.06819v1, p. 17). Let `A` be an operator on
`n` qubits (not necessarily unitary) with `χ_C(A) ≤ k`. For `k ≥ 2` and every integer
`2 ≤ r ≤ k`, `Λ_C(A)² ≤ (2k)^{4r} ((4^{⌊k/r⌋+1} - 1)/3) 2^{-n} ‖A‖_F²` (eq. (4.8)); for every
`k ≥ 1`, `Λ_C(A)² ≤ ((4^k - 1)/3) 2^{-n} ‖A‖_F²` (eq. (4.9)). -/
theorem theorem_4_7 (n k : ℕ) (A : Op n) (hA : cliffRank A ≤ k) :
    (2 ≤ k → ∀ r : ℕ, 2 ≤ r → r ≤ k →
      lamC A ^ 2 ≤ (2 * (k : ℝ)) ^ (4 * r) * (((4 : ℝ) ^ (k / r + 1) - 1) / 3) *
        ((2 : ℝ) ^ n)⁻¹ * frobSq A) ∧
    (1 ≤ k → lamC A ^ 2 ≤ (((4 : ℝ) ^ k - 1) / 3) * ((2 : ℝ) ^ n)⁻¹ * frobSq A) := by sorry

end StabExtentRank
