-- Prove2me | Theorems.hex_10.hex_7a.Thm_ProperEqExtensive_Sec1_hypercube_properBR
-- name    : ProperEqExtensive.Sec1.hypercube_properBR
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T20:32:33.850628+00:00
-- url     : https://prove2.me/theorems/107a4720-b35a-5dee-903a-499bcf3c4a05
-- title:
--   Hypercube: $(\hat\epsilon,\hat\epsilon^2,\dots,\hat\epsilon^d)$ is an $\epsilon$-proper best response
-- statement:
--   This is the hypercube special case of the proper best response construction in Section 1.1 (equation (1)).
--
--   Let $S=\{0,1\}^d$ and $X=\operatorname{conv}S=[0,1]^d$. Let $u\in\mathbb R^d$ be a utility vector whose entries are nonpositive and sorted,
--
--   $$u[d]\le u[d-1]\le\dots\le u[1]\le 0 .$$
--
--   Let $0<\epsilon\le1$, and let $\hat\epsilon$ satisfy
--
--   $$0<\hat\epsilon\le\frac{\epsilon^{2^d+1}}{16\cdot 4^d\,(2d+1)} .$$
--
--   Then
--
--   $$x=(\hat\epsilon,\hat\epsilon^2,\dots,\hat\epsilon^d)\in[0,1]^d$$
--
--   is an $\epsilon$-proper best response to $u$ in the sense of Definition 3.1. That is, there is a full-support distribution $\lambda$ on $\{0,1\}^d$ with $\mathbb E_{s\sim\lambda}s=x$ and $\lambda(s)\le\epsilon\,\lambda(s')$ whenever $\langle u,s\rangle<\langle u,s'\rangle$.
--
--   The point of this example is that an $\epsilon$-proper best response over all $2^d$ vertices of the hypercube can be written down without sorting the vertices: one only sorts the $d$ coordinates of $u$. The bound $\hat\epsilon\approx\epsilon^{2^d}$ matches the source's remark that the construction requires $\hat\epsilon\sim\epsilon^{2^d}$.
--
--   **Formalization Note** Coordinates are indexed by `Fin d` from $0$, so $x_i=\hat\epsilon^{\,i+1}$, and the sortedness hypothesis reads $i\le j\Rightarrow u_j\le u_i$. The vertex set is the image of `Fin d → Bool` in $\mathbb R^d$, and Definition 3.1 is `IsEpsProperBRVert`. The explicit threshold is $\hat\epsilon\le\frac12\,\epsilon^{N+1}/(8N^2m)$ with $N=2^d$ pure strategies and $m=2d+1$ sequences of the tree-form decision problem encoding the hypercube.
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), Section 1.1 'Special case: the hypercube', equation (1) and the claim that it is an ε-proper best response with ε̂ ∼ ε^{2^d}, pp. 2-3 (PDF pp. 4-5).

import Mathlib
import Definitions.hex_db.hex_8c.Def_ProperEqExtensive_Game

namespace ProperEqExtensive.Sec1

open ProperEqExtensive

theorem hypercube_properBR {d : ℕ} (u : Fin d → ℝ) (hu0 : ∀ i, u i ≤ 0)
    (hsort : ∀ i j : Fin d, i ≤ j → u j ≤ u i) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (e : ℝ) (he0 : 0 < e) (he : e ≤ ε ^ (2 ^ d + 1) / (16 * ((2 : ℝ) ^ d) ^ 2 * (2 * d + 1))) :
    IsEpsProperBRVert (Finset.univ.image (fun b : Fin d → Bool => fun i => if b i then (1 : ℝ) else 0))
      u ε (fun i => e ^ (i.val + 1)) := by sorry

end ProperEqExtensive.Sec1
