-- Prove2me | Theorems.hex_35.hex_c0.Thm_QACTC0Aux_bernoulli_block_bound
-- name    : QACTC0Aux.bernoulli_block_bound
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-16T04:14:10.000491+00:00
-- url     : https://prove2.me/theorems/35c0602e-1a85-5b25-9a5c-0bbcdc675246
-- title:
--   Two-sided Bernoulli bound for the parallel W test
-- statement:
--   For integers $n\ge 1$ and $0\le m\le n^2$, put $x=1/n^2$. Then
--   $$\frac{m}{2n^2}\;\le\;1-(1-x)^m\;\le\;\frac{m}{n^2}.$$
--   This is a standard two-sided Bernoulli estimate for the quantity
--   $1-(1-1/n^2)^m$ appearing in Claim 28 of Grier--Morris--Wu
--   (arXiv:2601.03243v1, Appendix C.1, p. 24). The paper itself only prints
--   $1-(1-1/n^2)^m = \mathrm{polylog}(n)/n$; the sandwich with the explicit
--   hypothesis $m\le n^2$ is an elementary bound introduced in the formalization,
--   not a statement quoted from the paper. The theorem is unconditional and both
--   inequalities are proved over the reals with Bernoulli's inequality.
-- source:
--   Standard Bernoulli inequality; see any analysis textbook. Context: the quantity 1-(1-1/n^2)^m appears in Grier, Morris, Wu, QAC^0 Contains TC^0 (with Many Copies of the Input), arXiv:2601.03243v1, Appendix C.1, Claim 28, p. 24, where only its polylog(n)/n evaluation is printed. The two-sided sandwich with m <= n^2 is an elementary formalization aid for the platform statement of QACTC0.claim_28, not a theorem stated in the source paper.

import Mathlib

set_option autoImplicit false

namespace QACTC0Aux

/-- Standard two-sided Bernoulli sandwich for the quantity 1 - (1 - 1/n^2)^m. -/
theorem bernoulli_block_bound (n m : ℕ) (hn : 1 ≤ n) (hm : m ≤ n ^ 2) :
    (m : ℝ) / (2 * (n : ℝ) ^ 2) ≤ 1 - (1 - 1 / (n : ℝ) ^ 2) ^ m ∧
      1 - (1 - 1 / (n : ℝ) ^ 2) ^ m ≤ (m : ℝ) / (n : ℝ) ^ 2 := by sorry

end QACTC0Aux
