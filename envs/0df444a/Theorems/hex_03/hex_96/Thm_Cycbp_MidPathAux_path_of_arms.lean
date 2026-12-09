-- Prove2me | Theorems.hex_03.hex_96.Thm_Cycbp_MidPathAux_path_of_arms
-- name    : Cycbp.MidPathAux.path_of_arms
-- status  : Proved
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T07:10:42.306056+00:00
-- url     : https://prove2.me/theorems/03961e8a-4da9-541a-8153-bab04c2ba354
-- title:
--   Index sequences along the two arms of a fold walk give a path of $G_1$
-- statement:
--   Let $k\ge 3$ and $b=k-1$. Let $G$ be a simple graph on a vertex type $V$, and $L,c\in\mathbb N$. Let $u$ be a *fold walk* of length $L$ with fold index $c$ (`FoldWalk G u L c`): a map $u:\mathbb N\to V$, written $u_p=u(p)$, such that $u_pu_{p+1}$ is an edge of $G$ for every $p<L$, and such that repetitions occur only at positions symmetric about the fold edge $u_cu_{c+1}$, that is, whenever $0\le p<q\le L$ and $u_p=u_q$ we have $p+q=2c+1$, with $c<L\le 2c+1$ and $u_0\neq u_L$. For $j\in\mathbb N$ write $G_j$ for the graph after $j$ rounds of the $C_k$-bootstrap process started at $G$ (`Cycbp.proc k G j`): $G_0=G$, and $G_{j+1}$ consists of the edges of $G_j$ together with every pair $xy$, $x\neq y$, such that $G_j$ contains a path on exactly $k$ vertices from $x$ to $y$ (so that adding $xy$ completes a copy of $C_k$). Write $v_j=u_{c-j}$ ($0\le j\le c$) and $w_j=u_{c+1+j}$ ($0\le j\le L-1-c$) for the vertices of the two arms.
--
--   Let $A,B:\mathbb N\to\mathbb N$ and $n,n'\ge 1$ satisfy:
--
--   1. $A(0)=0$, $A(n-1)=c$, $B(0)=0$, $B(n'-1)=L-1-c$;
--   2. $A(i)\le c$ for all $i<n$, and $B(j)\le L-1-c$ for all $j<n'$;
--   3. consecutive values differ by exactly $1$ or exactly $b$: $|A(i+1)-A(i)|\in\{1,b\}$ whenever $i+1<n$, and $|B(j+1)-B(j)|\in\{1,b\}$ whenever $j+1<n'$;
--   4. $A$ is injective on $\{0,\dots,n-1\}$ and $B$ is injective on $\{0,\dots,n'-1\}$;
--   5. if $A(i)=B(j)$ with $i<n$, $j<n'$, then this common value is $0$ or $c$.
--
--   Define $f(i)=v_{A(n-1-i)}=u_{c-A(n-1-i)}$ for $i<n$ and $f(i)=w_{B(i-n)}=u_{c+1+B(i-n)}$ for $i\ge n$ (the position map `armPos`). Then
--
--   $$v_{A(n-1)},\dots,v_{A(0)},\,w_{B(0)},\dots,w_{B(n'-1)}$$
--
--   that is, $f(0),\dots,f(n+n'-1)$, is a path of $G_1$ on $n+n'$ pairwise distinct vertices from $u_0$ to $u_L$ (`IsPathFn`: consecutive entries adjacent in $G_1$, all entries distinct, first entry $u_0$, last entry $u_L$).
--
--   **Role.** This reduces the construction of an odd path of $G_1$ between the ends of a fold walk to the choice of two index sequences; it is used in the mid-length case of the even-case upper bound for non-bipartite graphs in the Lean proof of Theorem 1.2 of Fabian, Morris and Szabó.
-- source:
--   Lean 4 formalization of Theorem 1.2 of D. Fabian, P. Morris, T. Szabó, "Slow graph bootstrap percolation I: Cycles", arXiv:2308.00498v3 (https://arxiv.org/abs/2308.00498v3); support item of the proof tree of FMS1.maxRunningTime_cycleGraph.

import Definitions.hex_64.hex_f2.Def_FMS1_Even_Upper_NonBip_MidPath

namespace Cycbp

universe u

namespace MidPathAux

variable {V : Type u} {G : SimpleGraph V}

theorem path_of_arms {k b : ℕ} (hk : 3 ≤ k) (hb : k - 1 = b) {u : ℕ → V} {L c : ℕ}
    (hf : FoldWalk G u L c) (hcL : c < L) (hL : L ≤ 2 * c + 1) (hne : u 0 ≠ u L)
    (A B : ℕ → ℕ) (n n' : ℕ) (hn : 0 < n) (hn' : 0 < n')
    (hA0 : A 0 = 0) (hAn : A (n - 1) = c) (hB0 : B 0 = 0) (hBn : B (n' - 1) = L - 1 - c)
    (hAle : ∀ i, i < n → A i ≤ c) (hBle : ∀ j, j < n' → B j ≤ L - 1 - c)
    (hAst : ∀ i, i + 1 < n → A (i + 1) = A i + 1 ∨ A i = A (i + 1) + 1 ∨
      A (i + 1) = A i + b ∨ A i = A (i + 1) + b)
    (hBst : ∀ j, j + 1 < n' → B (j + 1) = B j + 1 ∨ B j = B (j + 1) + 1 ∨
      B (j + 1) = B j + b ∨ B j = B (j + 1) + b)
    (hAinj : ∀ i j, i < n → j < n → A i = A j → i = j)
    (hBinj : ∀ i j, i < n' → j < n' → B i = B j → i = j)
    (hAB : ∀ i j, i < n → j < n' → A i = B j → A i = 0 ∨ A i = c) :
    IsPathFn (proc k G 1) (n + n') (fun i => u (armPos n c A B i)) (u 0) (u L) := by sorry

end MidPathAux

end Cycbp
