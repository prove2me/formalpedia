-- Prove2me | Theorems.hex_46.hex_41.Thm_CitySIS_sis_total
-- name    : CitySIS.sis_total
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-07T22:31:00.37283+00:00
-- url     : https://prove2.me/theorems/4641fb5f-84f0-5595-8949-834c3735f5bf
-- title:
--   Compression: every key has an $\mathrm{SIS}_1$ solution when $q^n < 2^m$
-- statement:
--   Let $q \ge 1$, $n \ge 0$ and let $\iota$ be a finite set with $m = |\iota|$. If $q^n < 2^m$, then for every matrix $A \in \mathbb{Z}_q^{n \times \iota}$ there is a nonzero $z \in \{-1,0,1\}^\iota$ with $Az \equiv 0 \pmod q$.
-- source:
--   Pigeonhole remark; see M. Ajtai, Generating hard instances of lattice problems, STOC 1996, https://doi.org/10.1145/237814.237838; D. Micciancio, O. Regev, Lattice-based cryptography, in Post-Quantum Cryptography, Springer 2009, https://doi.org/10.1007/978-3-540-88702-7_5 (cited by content; internal numbering not checked)

import Mathlib
import Definitions.hex_cc.hex_05.Def_CitySIS

namespace CitySIS

/-- **Compression gives SIS solutions** (pigeonhole). If `q ^ n < 2 ^ |ι|`, every matrix
`A ∈ ℤ_q^{n × ι}` has a nonzero `z ∈ {-1, 0, 1}^ι` with `A z = 0 mod q`. -/
theorem sis_total {q n : ℕ} [NeZero q] {ι : Type} [Fintype ι] [DecidableEq ι]
    (h : q ^ n < 2 ^ Fintype.card ι) (A : Mat q n ι) :
    ∃ z : ι → ℤ, IsSIS 1 A z := by
  sorry

end CitySIS
