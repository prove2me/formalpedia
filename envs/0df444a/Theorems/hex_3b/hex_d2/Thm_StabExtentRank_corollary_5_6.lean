-- Prove2me | Theorems.hex_3b.hex_d2.Thm_StabExtentRank_corollary_5_6
-- name    : StabExtentRank.corollary_5_6
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:45:18.081974+00:00
-- url     : https://prove2.me/theorems/3bd2ffe0-99ff-57dd-85b6-5c7d1f87b16d
-- title:
--   Corollary 5.6 — exact quadratic uncertainty for AND
-- statement:
--   As $n\to\infty$,
--   $$Q(n)=R_2(\mathrm{AND}_n)=\Omega\Big(\frac{n^2}{\log n}\Big),\tag{5.5}$$
--   that is, there are $c>0$ and $N$ with $Q(n)\ge cn^2/\log_2n$ for all $n\ge N$. Moreover every nonzero rank-one operator $A$ on $n$ qubits has Clifford rank $\chi_C(A)\ge cn^2/\log_2n$ for $n\ge N$, with $c,N$ independent of $A$.
--
--   This is a nearly quadratic lower bound for representing AND exactly by quadratic phases.
--
--   Differences from the source:
--   - reading: Ω(n²/log n) as n → ∞ → ∃ c > 0 ∃ N ∀ n ≥ N, with log to base two; in the second clause c, N are uniform over rank-one operators; reason: universal constants (Section 2 conventions)
-- source:
--   Sinha and Lovitz, Improved bounds on stabilizer extent and Clifford rank, arXiv:2610.06819v1, Corollary 5.6, p. 19

import Mathlib
import Definitions.hex_93.hex_34.Def_StabilizerRank
import Definitions.hex_28.hex_73.Def_StabExtentRank_Basic
import Definitions.hex_9d.hex_66.Def_StabExtentRank_Norms
import Definitions.hex_d7.hex_55.Def_StabExtentRank_Functions

open Matrix StabilizerRank
open scoped ComplexConjugate

namespace StabExtentRank

/-- Corollary 5.6 (Exact quadratic uncertainty for AND; arXiv:2610.06819v1, p. 19). As
`n → ∞`, `Q(n) = R_2(AND_n) = Ω(n² / log n)` (eq. (5.5)); and every nonzero rank-one operator on
`n` qubits has Clifford rank `Ω(n² / log n)`, with constants uniform in the operator. -/
theorem corollary_5_6 :
    (∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      c * (n : ℝ) ^ 2 / Real.logb 2 n ≤ (quadRankAnd n : ℝ)) ∧
    (∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ A : Op n, A.rank = 1 →
      c * (n : ℝ) ^ 2 / Real.logb 2 n ≤ (cliffRank A : ℝ)) := by sorry

end StabExtentRank
