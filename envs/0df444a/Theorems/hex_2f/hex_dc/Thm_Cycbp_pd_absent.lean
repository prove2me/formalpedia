-- Prove2me | Theorems.hex_2f.hex_dc.Thm_Cycbp_pd_absent
-- name    : Cycbp.pd_absent
-- status  : Proved
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T05:43:22.024378+00:00
-- url     : https://prove2.me/theorems/2fdc39ed-8ea1-5d89-ac1a-a504cbe6a6a1
-- title:
--   The pair $v_\ell w_\ell$ is not an edge of the $C_k$-process on $P^\Delta_\ell$ at time $r-1$
-- statement:
--   Let $P^\Delta_\ell$ (`PD ℓ`) be the \"path with a triangle\" on the $\ell+3$ vertices $0,1,\dots,\ell+2$: vertex $j\le \ell$ is $v_j$, vertex $\ell+1$ is $w_0$ and vertex $\ell+2$ is $w_\ell$. Each vertex has an index $\pi(x)$ (`pidx ℓ x`): $\pi(v_j)=j$, $\pi(w_0)=0$, $\pi(w_\ell)=\ell$. Two distinct vertices are adjacent iff their indices differ by exactly $1$ or both indices are $0$; so $P^\Delta_\ell$ is the path $v_0v_1\cdots v_\ell$ together with $w_0$ joined to $v_0,v_1$ and $w_\ell$ joined to $v_{\ell-1}$.
--
--   Here the $C_k$-bootstrap process started from a graph $G$ is the sequence $G_0=G$, $G_{i+1}=G_i$ plus every pair $xy$ of distinct vertices joined in $G_i$ by a simple path on exactly $k$ vertices (so that adding $xy$ completes a copy of $C_k$); $G_i$ is the graph after $i$ rounds (`proc k G i`).
--
--   Let $k\ge 4$ be even, $\ell\ge k-1$, $r\ge 2$, and suppose
--   $$
--   2\ell+k^2=(k-1)^{r-1}+5k-5 .
--   $$
--   Then $v_\ell$ (vertex $\ell$, `pdV ℓ`) and $w_\ell$ (vertex $\ell+2$, `pdW ℓ`) are not adjacent in $G_{r-1}$, the graph after $r-1$ rounds of the $C_k$-process started from $P^\Delta_\ell$.
--
--   Together with the presence of $v_\ell w_\ell$ in the final graph, this shows that the process on $P^\Delta_\ell$ runs for at least $r$ rounds; it is the core of the lower bound for even $k$ in the Lean proof of Theorem 1.2 of the paper.
-- source:
--   Lean 4 formalization of Theorem 1.2 of D. Fabian, P. Morris, T. Szabó, "Slow graph bootstrap percolation I: Cycles", arXiv:2308.00498v3 (https://arxiv.org/abs/2308.00498v3); support item of the proof tree of FMS1.maxRunningTime_cycleGraph.

import Definitions.hex_c7.hex_56.Def_FMS1_Even_Lower_PD

namespace Cycbp

theorem pd_absent {k ℓ r : ℕ} (hk : 4 ≤ k) (heven : Even k) (hℓ : k - 1 ≤ ℓ) (hr : 2 ≤ r)
    (harith : 2 * ℓ + k ^ 2 = (k - 1) ^ (r - 1) + 5 * k - 5) :
    ¬ (proc k (PD ℓ) (r - 1)).Adj (pdV ℓ) (pdW ℓ) := by sorry

end Cycbp
