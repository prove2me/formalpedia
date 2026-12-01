-- Prove2me | Theorems.hex_04.hex_c8.Thm_HILL_PRG_owf_degeneracy_bound
-- name    : HILL.PRG.owf_degeneracy_bound
-- status  : Proved
-- author  : @axhoover
-- created : 2026-11-30T22:25:03.107898+00:00
-- url     : https://prove2.me/theorems/04c80abc-2390-5a61-85f1-0570ea37dc57
-- title:
--   One-way functions have no image with more than half the preimages
-- statement:
--   Let $f:\{0,1\}^n\to\{0,1\}^{\ell_n}$ be a one-way function. Then for all sufficiently large $n$ and every $x\in\{0,1\}^n$, the approximate degeneracy of Definition 2.13 satisfies
--
--   $$
--   \tilde D_f(f(x))=\big\lceil\log_2\#\mathrm{pre}_f(f(x))\big\rceil\ \le\ n-1 .
--   $$
--
--   Equivalently, no image point has more than $2^{n-1}$ preimages: otherwise a uniformly random guess would invert $f$ with probability greater than $1/4$. The paper uses this implicitly when it takes the index $i$ in (6.3) from $\{0,\dots,n-1\}$; the formalized Lemma 6.4 (`HILL.PRG.lemma_6_4`) assumes it as a hypothesis.
--
--   **Formalization Note** One-wayness is the model's `IsOWF` (uniform PPT inverters); $\tilde D_f$ is `Dtilde`.
-- source:
--   Håstad, Impagliazzo, Levin, Luby, A Pseudorandom Generator from Any One-Way Function, SIAM J. Comput. 28(4), 1999, p. 1370 Definition 2.13 (approximate degeneracy), p. 1385 (6.3), and p. 1387 Lemma 6.4; https://www.cs.bu.edu/fac/lnd/pdf/hill.pdf

import Mathlib
import Definitions.hex_fd.hex_67.Def_HILL_PRG_Model

namespace HILL.PRG

/-- For a one-way function with input length `n`, eventually no image has more than
`2^{n-1}` preimages, i.e. `D̃_f(f(x)) ≤ n - 1` for every `x`. -/
theorem owf_degeneracy_bound (F : FunEns) (hf : ∀ n, F.t n = n) (hOWF : IsOWF F) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ x ∈ cube n,
      Dtilde (cube n) (F.f 0 n) (F.f 0 n x) ≤ n - 1 := by sorry

end HILL.PRG
