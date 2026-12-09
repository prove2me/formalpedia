-- Prove2me | Theorems.hex_41.hex_9e.Thm_Cycbp_pd_kpath_ends
-- name    : Cycbp.pd_kpath_ends
-- status  : Proved
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T05:40:48.595413+00:00
-- url     : https://prove2.me/theorems/419ed207-07b9-52d5-b8da-29d7f57c68d6
-- title:
--   Endpoints of a $k$-vertex path in the path-with-triangle graph $P^\Delta_\ell$
-- statement:
--   Let $P^\Delta_\ell$ (`PD ℓ`) be the \"path with a triangle\" on the $\ell+3$ vertices $0,1,\dots,\ell+2$: vertex $j\le \ell$ is $v_j$, vertex $\ell+1$ is $w_0$ and vertex $\ell+2$ is $w_\ell$. Each vertex has an index $\pi(x)$ (`pidx ℓ x`): $\pi(v_j)=j$, $\pi(w_0)=0$, $\pi(w_\ell)=\ell$. Two distinct vertices are adjacent iff their indices differ by exactly $1$ or both indices are $0$; so $P^\Delta_\ell$ is the path $v_0v_1\cdots v_\ell$ together with $w_0$ joined to $v_0,v_1$ and $w_\ell$ joined to $v_{\ell-1}$.
--
--   A path function (`IsPathFn G m f x y`) is a map $f:\mathbb N\to V$ such that $m\ge 1$, $f(0)=x$, $f(m-1)=y$, $f(0),\dots,f(m-1)$ are pairwise distinct and $f(t)f(t+1)$ is an edge of $G$ for every $t+1<m$; that is, a simple path on $m$ vertices (of length $m-1$) from $x$ to $y$.
--
--   Let $k\ge 4$ and $\ell\ge k-1$ be natural numbers, and let $f$ be a path function of $P^\Delta_\ell$ on $k$ vertices from $x$ to $y$. Then either the indices of the ends differ by exactly $k-1$, or both ends lie in the triangle $T=\{v_0,w_0,v_{k-2}\}$ (the vertices numbered $0$, $\ell+1$, $k-2$):
--   $$
--   \pi(x)+(k-1)=\pi(y)\ \text{ or }\ \pi(y)+(k-1)=\pi(x),\qquad\text{or}\qquad x,y\in\{v_0,w_0,v_{k-2}\}.
--   $$
--
--   This is a support lemma for the lower bound in the even case of Theorem 1.2 of Fabian, Morris and Szabó: it describes the pairs that get joined in the first round of the $C_k$-process on $P^\Delta_\ell$.
-- source:
--   Lean 4 formalization of Theorem 1.2 of D. Fabian, P. Morris, T. Szabó, "Slow graph bootstrap percolation I: Cycles", arXiv:2308.00498v3 (https://arxiv.org/abs/2308.00498v3); support item of the proof tree of FMS1.maxRunningTime_cycleGraph.

import Definitions.hex_07.hex_0e.Def_Cycbp_PathFn
import Definitions.hex_c7.hex_56.Def_FMS1_Even_Lower_PD

namespace Cycbp

theorem pd_kpath_ends {k ℓ : ℕ} (hk : 4 ≤ k) (hℓ : k - 1 ≤ ℓ) {f : ℕ → Fin (ℓ + 3)}
    {x y : Fin (ℓ + 3)} (hf : IsPathFn (PD ℓ) k f x y) :
    (pidx ℓ x + (k - 1) = pidx ℓ y ∨ pidx ℓ y + (k - 1) = pidx ℓ x) ∨
    ((x.val = 0 ∨ x.val = ℓ + 1 ∨ x.val = k - 2) ∧
      (y.val = 0 ∨ y.val = ℓ + 1 ∨ y.val = k - 2)) := by sorry

end Cycbp
