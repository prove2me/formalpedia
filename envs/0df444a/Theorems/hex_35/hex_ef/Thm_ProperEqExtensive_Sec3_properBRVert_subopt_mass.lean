-- Prove2me | Theorems.hex_35.hex_ef.Thm_ProperEqExtensive_Sec3_properBRVert_subopt_mass
-- name    : ProperEqExtensive.Sec3.properBRVert_subopt_mass
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T16:04:53.140493+00:00
-- url     : https://prove2.me/theorems/35ef4ddc-5804-5421-96de-331355e3ff6a
-- title:
--   $\varepsilon$-proper best responses put mass $\le\varepsilon|V|$ on suboptimal vertices
-- statement:
--   Let $V\subset\mathbb R^{\kappa}$ be a finite vertex set, $u$ a utility vector, $\varepsilon\ge0$, and $x$ an $\varepsilon$-proper best response to $u$ (Definition 3.1). Call a vertex $s\in V$ *suboptimal* if some $s'\in V$ has $\langle u,s\rangle<\langle u,s'\rangle$. Then the witnessing distribution $w$ (full support, $x=\sum_{s\in V}w(s)s$) puts total mass at most $\varepsilon|V|$ on suboptimal vertices:
--
--   $$\sum_{s\in V\ \text{suboptimal}}w(s)\ \le\ \varepsilon\,|V| .$$
--
--   As $\varepsilon\to0$, an $\varepsilon$-proper best response therefore concentrates on the optimal face of $X=\operatorname{conv}V$. This is the basic estimate behind the fact that limits of $\varepsilon$-proper best responses are best responses (Section 3).
--
--   **Formalization Note** The hypothesis is `IsEpsProperBRVert V u ε x`. The suboptimal vertices form the `Finset` filter `V.filter (fun s => ∃ s' ∈ V, ip u s < ip u s')`.
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), Definition 3.1, p. 7 (PDF p. 9).

import Mathlib
import Definitions.hex_db.hex_8c.Def_ProperEqExtensive_Game

namespace ProperEqExtensive.Sec3

open ProperEqExtensive

theorem properBRVert_subopt_mass {κ : Type} [Fintype κ] (V : Finset (κ → ℝ)) (u : κ → ℝ) (ε : ℝ)
    (hε : 0 ≤ ε) (x : κ → ℝ) (hx : IsEpsProperBRVert V u ε x) :
    ∃ w : (κ → ℝ) → ℝ, (∀ s ∈ V, 0 < w s) ∧ ∑ s ∈ V, w s = 1 ∧ x = ∑ s ∈ V, w s • s ∧
      ∑ s ∈ V.filter (fun s => ∃ s' ∈ V, ip u s < ip u s'), w s ≤ ε * V.card := by sorry

end ProperEqExtensive.Sec3
