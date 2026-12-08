-- Prove2me | Theorems.hex_43.hex_4e.Thm_TCS500_Atlas_TCS7384
-- name    : TCS500.Atlas.TCS7384
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:44:37.824207+00:00
-- url     : https://prove2.me/theorems/434e09ec-232e-575a-b652-7f5199165a81
-- title:
--   Polynomial-query adaptive tolerant monotonicity testing (TCS-7384)
-- statement:
--   For every pair of fixed rational constants $0<a<b\le1/2$, do there exist constants $C_{a,b}>0$ and $q_{a,b}\in\mathbb N_0$ such that
--
--   $$
--   Q(n;a,b)\le C_{a,b}(n+1)^{q_{a,b}}\qquad\text{for every }n\ge1?
--   $$
--
--    Here $Q(n;a,b)$ is the randomized adaptive value-query complexity, defined below, of accepting Boolean functions at uniform distance at most $a$ from monotonicity and rejecting those at distance at least $b$, with success probability at least $2/3$. Computation between queries is unrestricted.
--
--   The domain $\{0,1\}^n$ has the coordinatewise partial order: $x\le y$ if $x_i\le y_i$ for all $i$. A function $g:\{0,1\}^n\to\{0,1\}$ is monotone if $g(x)\le g(y)$ whenever $x\le y$. For arbitrary $f$, define
--
--   $$
--   \operatorname{dist}(f,\mathrm{MON}_n)=\min_{g\in\mathrm{MON}_n}2^{-n}|\{x:f(x)\ne g(x)\}|.
--   $$
--
--    The input function is unknown and is accessed by exact value queries at chosen vertices. Query locations may depend on all previous answers and internal randomness. Arbitrary computation between queries is free.
--
--   A tester must accept every function of distance at most $a$ with probability at least $2/3$, and reject every function of distance at least $b$ with probability at least $2/3$. No guarantee is imposed for distances strictly between the thresholds. Both types of errors are allowed. $Q(n;a,b)$ is the smallest worst-case number of queries of any randomized decision tree satisfying these guarantees for all input functions. Probability is only over that tree's internal randomness. Repeated queries count as queries, and there is no free labelled sampling oracle; uniformly chosen test points can of course be queried. An entire truth-table query budget of $2^n$ always makes the quantity finite.
--
--   The requested asymptotics take $n\to\infty$ with $a,b$ fixed; upper and lower multiplicative constants may depend on these thresholds. Since either the constant-zero or constant-one function differs from $f$ on at most half the domain, every distance is at most $1/2$. Therefore $Q(n;a,b)=0$ when $b>1/2$; those formal parameter pairs are trivial. The substantive regime has $b\le1/2$.
--
--   A nonadaptive tester chooses all queried points before receiving any answers. A lower bound restricted to such testers does not automatically apply to the adaptive trees defining this card. Ordinary monotonicity testing is the separate case where the acceptance threshold is zero; tolerance here requires accepting all functions within positive distance $a$.
--
--   For each fixed tolerance pair $a,b$, prove in Lean a polynomial adaptive query bound for the two promised classes at success probability $2/3$, or exhibit one fixed pair for which every polynomial query bound fails.
-- source:
--   TCS-7384, Polynomial-query adaptive tolerant monotonicity testing, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-7384. Xi Chen; Anindya De; Yuhao Li; Shivam Nadimpalli; Rocco A. Servedio Mildly Exponential Lower Bounds on Tolerant Testers for Monotonicity, Unateness, and Juntas, Version 1, 21 September 2023; abstract and nonadaptive tolerant-monotonicity theorem, published SODA 2024. https://arxiv.org/abs/2309.12513. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupD/Codes.lean (TCS500.Full.D.tolerantMono).

import Definitions.hex_72.hex_be.Def_TCS500_D_Foundations

theorem TCS500.Atlas.TCS7384 :
    TCS500.Full.D.tolerantMono := by sorry
