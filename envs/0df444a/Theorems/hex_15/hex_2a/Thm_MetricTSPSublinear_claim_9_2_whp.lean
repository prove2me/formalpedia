-- Prove2me | Theorems.hex_15.hex_2a.Thm_MetricTSPSublinear_claim_9_2_whp
-- name    : MetricTSPSublinear.claim_9_2_whp
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T23:28:42.818774+00:00
-- url     : https://prove2.me/theorems/152aa291-3019-5e7c-a5c0-a8d96d755aca
-- title:
--   Claim 9.2: Prim reaches $S_{\mathrm{root}}$ within $k$ iterations except w.p. $n e^{-ks/n}$
-- statement:
--   The high-probability iteration bound in the proof of **Claim 9.2** of Azarmehr–Behnezhad: "consider any vertex $v$. Take the order in which the vertices are discovered when Prim's algorithm starts at $\{v\}$. Note that this ordering is independent of $S_{\mathrm{root}}$. Therefore, since $S_{\mathrm{root}}$ contains $S_0$, which is a sample of size $n^{1-a_0}$, there will be a vertex of $S_{\mathrm{root}}$ in the first $\tilde O(n^{a_0})$ vertices of the ordering, with high probability. Therefore, Prim's algorithm reaches $S_{\mathrm{root}}$ within $\tilde O(n^{a_0})$ iterations."
--
--   **Setting.**
--
--   1. $d$ is a weight function on $V=\{0,\dots,n-1\}$. For a root set $R$ and a start vertex $v$, `primPath d R v` lists the edges added by Prim's algorithm started at $\{v\}$, which stops as soon as its component meets $R$. Its length is the number of iterations.
--   2. A sample $u=(u_1,\dots,u_s)\in V^s$ consists of $s$ independent uniform vertices, and $S_u=\{u_1,\dots,u_s\}$. Let $k\ge1$.
--
--   **Claim.** The number of samples $u$ for which there exist a nonempty root set $R\supseteq S_u$ and a vertex $v$ such that Prim's algorithm from $v$ runs for at least $k$ iterations before reaching $R$ is at most $n\cdot n^se^{-ks/n}$. Equivalently,
--   $$\Pr\big[\exists R\supseteq S_u,\ \exists v:\ |\mathrm{primPath}(R,v)|\ge k\big]\le n\,e^{-ks/n}.$$
--
--   With $s=n^{1-a_0}$ and $k=Cn^{a_0}\log n$, the following holds with high probability, simultaneously for every root set $S_{\mathrm{root}}\supseteq S_0$ and every start vertex: Prim reaches $S_{\mathrm{root}}$ within $k$ iterations. This gives the $\tilde O(n^{1+a_0})$ query bound of Claim 9.2.
--
--   **Formalization Note** The discovery order is the run `primPairs d ∅ v`, which uses no roots. Counting over $V^s$ (`Fin s → Fin n`) is the uniform probability space.
-- source:
--   Azarmehr, Behnezhad, Metric TSP in Sublinear Time: Breaking Two Approximation, arXiv:2611.04283, Section 9.1, proof of Claim 9.2, query complexity paragraph (p.35)

import Mathlib
import Definitions.hex_62.hex_cd.Def_MetricTSPSublinear_rootedKruskal

namespace MetricTSPSublinear

theorem claim_9_2_whp {n : ℕ} (d : Fin n → Fin n → ℝ) (s k : ℕ) (hk : 1 ≤ k) :
    ((Finset.univ.filter (fun u : Fin s → Fin n => ∃ R : Finset (Fin n), R.Nonempty ∧
        Finset.univ.image u ⊆ R ∧ ∃ v, k ≤ (RootedKruskal.primPath d R v).length)).card : ℝ) ≤
      (n : ℝ) * ((n : ℝ) ^ s * Real.exp (-(k : ℝ) * s / n)) := by sorry

end MetricTSPSublinear
