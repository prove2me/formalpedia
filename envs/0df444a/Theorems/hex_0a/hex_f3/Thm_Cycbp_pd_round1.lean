-- Prove2me | Theorems.hex_0a.hex_f3.Thm_Cycbp_pd_round1
-- name    : Cycbp.pd_round1
-- status  : Proved
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T05:40:56.595283+00:00
-- url     : https://prove2.me/theorems/0af38740-32f6-5a95-bd38-9ffc93360980
-- title:
--   Edges of $P^\Delta_\ell$ after one round of the $C_k$-process
-- statement:
--   Let $P^\Delta_\ell$ (`PD ℓ`) be the \"path with a triangle\" on the $\ell+3$ vertices $0,1,\dots,\ell+2$: vertex $j\le \ell$ is $v_j$, vertex $\ell+1$ is $w_0$ and vertex $\ell+2$ is $w_\ell$. Each vertex has an index $\pi(x)$ (`pidx ℓ x`): $\pi(v_j)=j$, $\pi(w_0)=0$, $\pi(w_\ell)=\ell$. Two distinct vertices are adjacent iff their indices differ by exactly $1$ or both indices are $0$; so $P^\Delta_\ell$ is the path $v_0v_1\cdots v_\ell$ together with $w_0$ joined to $v_0,v_1$ and $w_\ell$ joined to $v_{\ell-1}$.
--
--   Here the $C_k$-bootstrap process started from a graph $G$ is the sequence $G_0=G$, $G_{i+1}=G_i$ plus every pair $xy$ of distinct vertices joined in $G_i$ by a simple path on exactly $k$ vertices (so that adding $xy$ completes a copy of $C_k$); $G_i$ is the graph after $i$ rounds (`proc k G i`).
--
--   Let $k\ge 4$ and $\ell\ge k-1$, and let $xy$ be an edge of $G_1$, the graph after one round of the $C_k$-process started from $P^\Delta_\ell$. Then the indices of $x$ and $y$ differ by exactly $1$ or exactly $k-1$, or both $x$ and $y$ lie in the triangle $T=\{v_0,w_0,v_{k-2}\}$ (the vertices numbered $0$, $\ell+1$, $k-2$):
--   $$
--   |\pi(x)-\pi(y)|\in\{1,\,k-1\}\qquad\text{or}\qquad x,y\in\{v_0,w_0,v_{k-2}\}.
--   $$
--
--   This is the base case of the edge invariant used for the lower bound in the even case of Theorem 1.2 of the paper (the graph $P^\Delta_\ell$ is the extremal example there); the hypothesis $\ell\ge k-1$ is needed for this description.
-- source:
--   Lean 4 formalization of Theorem 1.2 of D. Fabian, P. Morris, T. Szabó, "Slow graph bootstrap percolation I: Cycles", arXiv:2308.00498v3 (https://arxiv.org/abs/2308.00498v3); support item of the proof tree of FMS1.maxRunningTime_cycleGraph.

import Definitions.hex_c7.hex_56.Def_FMS1_Even_Lower_PD

namespace Cycbp

theorem pd_round1 {k ℓ : ℕ} (hk : 4 ≤ k) (hℓ : k - 1 ≤ ℓ) {x y : Fin (ℓ + 3)}
    (h : (proc k (PD ℓ) 1).Adj x y) :
    (pidx ℓ x + 1 = pidx ℓ y ∨ pidx ℓ y + 1 = pidx ℓ x ∨
      pidx ℓ x + (k - 1) = pidx ℓ y ∨ pidx ℓ y + (k - 1) = pidx ℓ x) ∨
    ((x.val = 0 ∨ x.val = ℓ + 1 ∨ x.val = k - 2) ∧
      (y.val = 0 ∨ y.val = ℓ + 1 ∨ y.val = k - 2)) := by sorry

end Cycbp
