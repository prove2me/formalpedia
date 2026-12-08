-- Prove2me | Theorems.hex_3b.hex_a1.Thm_TCS500_Atlas_TCS6611
-- name    : TCS500.Atlas.TCS6611
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:44:34.43557+00:00
-- url     : https://prove2.me/theorems/3ba1f048-3894-5d97-9ff3-5c0d43eeae26
-- title:
--   Permanent versus determinant (TCS-6611)
-- statement:
--   Over $\mathbb C$, is the determinantal complexity of the permanent not bounded above by any polynomial? Precisely, writing $d_n=\operatorname{dc}_{\mathbb C}(\operatorname{perm}_n)$ as defined below, is it true that for every triple of integers $B,k,N\ge1$ there is an integer $n\ge N$ with $d_n>B(n+1)^k$? The matrices in the definition are unrestricted exact affine-linear representations over $\mathbb C$.
--
--   For an integer $n\ge1$, let $X=(x_{ij})_{1\le i,j\le n}$ consist of $n^2$ algebraically independent commuting variables over $\mathbb C$. Let $S_n$ be the set of all permutations of $\{1,\ldots,n\}$, and set $\operatorname{perm}_n(X)=\sum_{\sigma\in S_n}\prod_{i=1}^n x_{i,\sigma(i)}$. For any $m\times m$ matrix $M$ over a commutative ring, $\det(M)=\sum_{\pi\in S_m}\operatorname{sgn}(\pi)\prod_{a=1}^m M_{a,\pi(a)}$, where $\operatorname{sgn}(\pi)=(-1)^{|\{(a,b):a<b,\ \pi(a)>\pi(b)\}|}$. Define $d_n$ to be the least integer $m\ge1$ for which there exist constant matrices $A_0,A_{ij}\in\mathbb C^{m\times m}$, one $A_{ij}$ for each input variable, such that
--
--   $$
--   \operatorname{perm}_n(X)=\det\!\left(A_0+\sum_{i=1}^n\sum_{j=1}^n x_{ij}A_{ij}\right)
--   $$
--
--    as an identity in $\mathbb C[x_{ij}:1\le i,j\le n]$. Thus every entry is a constant plus an arbitrary complex linear combination of all input variables. Equality means equality of every coefficient, equivalently equality for every complex assignment, not just Boolean assignments. Finite representations exist, so the minimum is defined; for example the known bound $d_n\le2^n-1$ suffices. The resource is the matrix dimension $m$, not its number of entries, coefficient bit lengths or time to find the matrices. Constants can be arbitrary complex numbers, independently for each $n$, with no computability or uniform construction requirement. Variables may be reused in any number of entries. No symmetry, sparsity, rank condition on $A_0$, sign restriction, read-once property or restriction on cancellation is imposed. A limit of determinants is not an exact representation unless some permitted matrix already has determinant equal to the permanent. Since every $d_n$ is finite, the formal assertion is equivalent to nonexistence of integers $B,k\ge1$ satisfying $d_n\le B(n+1)^k$ for all $n\ge1$: finitely many exceptions to an upper bound can be absorbed into $B$. The stated lower-bound quantifiers require arbitrarily large violating indices for every proposed polynomial, not eventual domination of that polynomial at every sufficiently large index.
--
--   Supply a complete mathematically correct proof checked in Lean of the quantified lower-bound proposition, or of its logical negation: there exist integers $B,k\ge1$ such that for every $n\ge1$ there exist an integer $1\le m\le B(n+1)^k$ and complex matrices $A_0,A_{ij}$ satisfying the exact polynomial identity above. A negative answer may prove existence of this nonuniform family without an algorithm to generate its constants. A positive answer must exclude all allowed affine-linear matrices for the relevant $n,m$, including those that break the permanent’s symmetries. A fixed-degree polynomial lower bound, a bound restricted to real coefficients or a restricted matrix class, or a lower bound for a different polynomial does not prove the proposition. A polynomial-size limiting representation alone does not refute this exact target.
-- source:
--   TCS-6611, Permanent versus determinant, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-6611. Mrinal Kumar; Ben Lee Volk A Lower Bound on Determinantal Complexity, CCC 2021, 4:1–4:12, published 8 July 2021. Full §§1.1–1.3, pages 4:1–4:3: affine determinantal complexity, finite representations, branching-program simulation, footnote 2 qualifying the relationship to VP versus VNP, and Theorem 1 on diagonal power sums. https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.CCC.2021.4. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupD/Circuits.lean (TCS500.Full.D.permanentDet).

import Definitions.hex_72.hex_be.Def_TCS500_D_Foundations

theorem TCS500.Atlas.TCS6611 :
    TCS500.Full.D.permanentDet := by sorry
