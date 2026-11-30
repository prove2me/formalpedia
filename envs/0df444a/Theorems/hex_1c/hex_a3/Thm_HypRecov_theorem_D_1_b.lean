-- Prove2me | Theorems.hex_1c.hex_a3.Thm_HypRecov_theorem_D_1_b
-- name    : HypRecov.theorem_D_1_b
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T17:19:06.994176+00:00
-- url     : https://prove2.me/theorems/1ca3c38e-c710-591c-b224-b46fa65c4684
-- title:
--   Theorem D.1(b) — order 1 does not suffice for k = 2
-- statement:
--   **Theorem D.1(b) (order $1$ does not suffice for $k=2$).** Let $r\ge 2$ and $n\ge 2r$. There are two simple $r$-uniform hypergraphs $E,E'$ on the vertex set $\{0,\dots,n-1\}$ with the same $1$-projection, i.e. $|\{e\in E: v\in e\}| = |\{e\in E': v\in e\}|$ for every vertex $v$, but with different sets of $2$-crisp edges: $\mathcal B_2(E)\ne\mathcal B_2(E')$, where $\mathcal B_2(H)=\bigcup_{S:\ \mathrm{cut}_H(S)<2}\delta_H(S)$.
--
--   This is exactly the second conjunct of Theorem D.1 (`HypRecov.theorem_D_1`), the statement "its observation order is $q=2$, which is optimal for $k=2$ when $n\ge 2r$": the only smaller order is $q=1$, and it does not determine $\mathcal B_2$.
-- source:
--   Zhang, Chen, Shen, Hypergraph Recovery from Anonymous Projection Streams, STOC 2027 submission (manuscript sha256 719dcfff4dc2eba2d8c5a3c51679a08cfb11f076546dea963c6376a2b9da2c82), Theorem D.1, p.37 (PDF p.38)

import Mathlib
import Definitions.hex_fb.hex_c4.Def_HypRecov_crisp
import Definitions.hex_68.hex_f5.Def_HypRecov_IsCorrect
import Definitions.hex_64.hex_89.Def_HypRecov_SketchGuarantee

namespace HypRecov

/-- **Theorem D.1(b) (Optimality of the order `q = 2` for `k = 2`).** Zhang, Chen, Shen,
*Hypergraph Recovery from Anonymous Projection Streams*, STOC 2027 submission (manuscript sha256
719dcfff…), Theorem D.1, p.37 (PDF p.38): "Its observation order is q = 2, which is optimal for
k = 2 when n ≥ 2r."

For `2 ≤ r` and `n ≥ 2r` order `1` does not suffice: there are two `r`-uniform hypergraphs on
`Fin n` with the same `1`-projection (every singleton lies in equally many edges of both) and
different `ℬ_2`. This is exactly the second conjunct of `HypRecov.theorem_D_1`.

**Formalization Note.** The only order below `2` is `q = 1`; optimality means the `1`-projection
does not determine `ℬ_2` (Theorem 3.4, p.7). -/
theorem theorem_D_1_b :
    ∀ n r : ℕ, 2 ≤ r → 2 * r ≤ n →
      ∃ E E' : Finset (Finset (Fin n)), (∀ e ∈ E, e.card = r) ∧ (∀ e ∈ E', e.card = r) ∧
        (∀ A : Finset (Fin n), A.card = 1 →
          (E.filter (fun e => A ⊆ e)).card = (E'.filter (fun e => A ⊆ e)).card) ∧
        crisp E 2 ≠ crisp E' 2 := by sorry

end HypRecov
