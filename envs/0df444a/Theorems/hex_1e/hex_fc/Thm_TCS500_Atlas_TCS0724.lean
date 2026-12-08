-- Prove2me | Theorems.hex_1e.hex_fc.Thm_TCS500_Atlas_TCS0724
-- name    : TCS500.Atlas.TCS0724
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T18:02:32.047642+00:00
-- url     : https://prove2.me/theorems/1efc560b-784e-5f5b-8c0e-35fa187570c9
-- title:
--   Subquadratic queries for convex optimization with near-linear memory (TCS-0724)
-- statement:
--   Does there exist a constant $\delta>0$ such that, for every sufficiently large dimension $d$, a deterministic first-order algorithm with $O(d\log d)$ retained bits uses $O(d^{2-\delta})$ queries and returns a point $z$ satisfying $f(z)-\min f\le1/d$ for every globally convex, Euclidean 1-Lipschitz function $f:\mathbb R^d\to\mathbb R$ with a global minimizer in the unit ball?
--
--   ### Definitions and conventions
--
--   Let $\mathcal F_d$ contain all convex functions $f:\mathbb R^d\to\mathbb R$ such that $|f(x)-f(y)|\leq\|x-y\|_2$ for every $x,y$, and such that some global minimizer $x_*$ satisfies $\|x_*\|_2\leq1$. A subgradient at $x$ is a vector $g$ with $f(y)\geq f(x)+\langle g,y-x\rangle$ for every $y\in\mathbb R^d$. A query at any $x\in\mathbb R^d$ returns the exact pair $(f(x),g)$ for any valid subgradient; correctness is required for every sequence of such choices. An $M$-bit, $t$-query algorithm consists of deterministic maps $\phi_i:\{0,1\}^M\to\mathbb R^d$, $\psi_i:\{0,1\}^M\times\mathbb R\times\mathbb R^d\to\{0,1\}^M$ for $1\leq i\leq t$, and $\zeta:\{0,1\}^M\to\mathbb R^d$. Starting with $s_0=0^M$, it queries $x_i=\phi_i(s_{i-1})$, receives $(f(x_i),g_i)$, and sets $s_i=\psi_i(s_{i-1},f(x_i),g_i)$. Its final output is $\zeta(s_t)$; for $t=0$ it is $\zeta(s_0)$. All maps may depend on $d,M,t,\varepsilon$, but not on the unknown function. They are unrestricted mathematical maps: computing an update can use arbitrary real operations and temporary memory. Only the retained state is limited; there is no runtime, uniformity or computability requirement on these maps. The iteration index is implicit in the maps and is not charged to memory. Queries and final outputs may be arbitrary points of $\mathbb R^d$. The constants in the memory and query bounds are universal. For each dimension the algorithm must attain error at most $1/d$ on every allowed function and every valid sequence of subgradients.
--
--   ### Answer criterion
--
--   Prove in Lean that some fixed $\delta>0$ and fixed constants in the resource bounds permit such algorithms for all sufficiently large $d$, or prove the negation for all choices of those constants.
-- source:
--   TCS-0724, Subquadratic queries for convex optimization with near-linear memory. https://vaclavrozhon.github.io/atlas/#TCS-0724
--   Blake Woodworth; Nathan Srebro Open Problem: The Oracle Complexity of Convex Optimization with Limited Memory 2019 Sections 2–4, especially Equation (4) and Question 1; Appendices A–C. https://proceedings.mlr.press/v99/woodworth19a.html
--   Moïse Blanchard; Junhui Zhang; Patrick Jaillet Quadratic Memory is Necessary for Optimal Query Complexity in Convex Optimization: Center-of-Mass is Pareto-Optimal 2023 Abstract: unit-ball model, polynomial-accuracy lower bound and endpoint claim. https://proceedings.mlr.press/v195/blanchard23a.html
--   Moïse Blanchard; Junhui Zhang; Patrick Jaillet Memory-Constrained Algorithms for Convex Optimization 2023 Abstract: recursive cutting-plane tradeoffs and high-accuracy regime. https://papers.neurips.cc/paper_files/paper/2023/hash/1395b425d06a50e42fafe91cf04f3a98-Abstract-Conference.html
--   Michael Menart; Aleksandar Nikolov; Ohad Shamir Stronger Memory-Query Tradeoffs for Convex Optimization: The Limitations of Subquadratic Memory 2026 Version 1, Sections 1.1–1.3: model, lower bounds, and comparison with previous work. https://arxiv.org/abs/2607.24827

import Definitions.hex_c5.hex_bf.Def_TCS500_Target_0724

theorem TCS500.Atlas.TCS0724 :
    Atlas500.B.tcs0724SubquadraticQueries := by sorry
