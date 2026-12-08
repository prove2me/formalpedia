-- Prove2me | Theorems.hex_0c.hex_95.Thm_CoherentZThreshold_eq_112
-- name    : CoherentZThreshold.eq_112
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T07:24:25.184039+00:00
-- url     : https://prove2.me/theorems/0c95ea9c-a820-5759-9bb0-0bdc7d34a0a1
-- title:
--   Eq. (112): the maximum degree of $\mathcal G_X$ is at most $c(r-1)$
-- statement:
--   For every $(r,c)$-QLDPC CSS code, every vertex $j$ of the adjacency graph $\mathcal G_X$ has $\deg(j)\le c(r-1)$; hence the maximum degree satisfies $\Delta\le c(r-1)$.
--
--   Differences from the source:
--   - encoding: a CSS code of Sec. II B with fixed logical matrices $O_X,O_Z$ → `CSSCode n mX mZ k`, bundling $H_X,H_Z,O_X,O_Z$ with full row rank, $H_ZH_X^\top=0$, (5) and (7)–(9); reason: the standing assumptions of Sec. II B as structure fields; the same codes
--   - generalization: $c(r-1)$ for $(r,c)$-QLDPC codes (implicitly $r\ge1$) → `c * (r - 1)` in ℕ for every $r$; reason: for $r\ge1$ this is the paper's value; at $r=0$ every row of $H_X$ is zero, every degree is $0$ and the Lean bound $0$ still holds
--   - encoding: constants $r$, $c$ bounding the row and column weights of $H_X$, $H_Z$ → `r c : ℕ`; reason: row and column weights are integers, so a real bound $r$ (resp. $c$) is the same condition as $\lfloor r\rfloor$ (resp. $\lfloor c\rfloor$); every constant built from $r$, $c$ ($\Delta_0$, $\delta_{\mathrm{th}}$, $t^r$) is monotone in the direction that makes the natural-number statement imply the real one
-- source:
--   Tamiya, Koashi, Proof of a positive coherent-error threshold for topological quantum codes, arXiv:2609.20708v1, Eq. (112), p. 12

import Mathlib
import Definitions.hex_49.hex_85.Def_CoherentZThreshold_Polymer

open Matrix Filter Topology

namespace CoherentZThreshold

/-- **Eq. (112)** (p. 12). For an `(r, c)`-QLDPC code, every vertex of the adjacency graph `G_X` has
degree at most `c(r − 1)`, so the maximum degree satisfies `∆ ≤ c(r − 1)`. -/
theorem eq_112 {n mX mZ k : ℕ} (C : CSSCode n mX mZ k) (r c : ℕ) (hC : C.IsQLDPC r c) :
    ∀ j : Fin n, degree C.HX j ≤ c * (r - 1) := by sorry

end CoherentZThreshold
