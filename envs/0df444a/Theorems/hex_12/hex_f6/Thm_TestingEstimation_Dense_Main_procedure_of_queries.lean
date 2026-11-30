-- Prove2me | Theorems.hex_12.hex_f6.Thm_TestingEstimation_Dense_Main_procedure_of_queries
-- name    : TestingEstimation.Dense.Main.procedure_of_queries
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T02:52:30.700238+00:00
-- url     : https://prove2.me/theorems/12f6349b-baa7-43c9-bfb5-c6aabc1dc3f5
-- title:
--   Oracle procedures that read fixed pair sets
-- statement:
--   Let $R$ be a finite nonempty set of random seeds, and for every seed $r$ let $S_r$ be a set of vertex pairs of $[n]$ and $\mathrm{out}_r$ a function of the input graph that depends only on the adjacencies of the pairs in $S_r$ (if two graphs agree on $S_r$, they give the same output). Then there is an oracle procedure (a uniform distribution over finitely many adaptive query trees) such that
--
--   1. for every graph $G$ and every event $E$, the probability that the procedure's output lies in $E$ equals the fraction of seeds $r\in R$ with $\mathrm{out}_r(G)\in E$;
--   2. on every input and every tree of the procedure, the number of edge queries is at most $|S_r|$ for some seed $r$.
--
--   This realizes the estimator of Theorem 2 as an actual query algorithm: for each seed it queries all pairs inside the sampled vertex sets (or the whole graph for small orders) and then computes its output without further queries.
-- source:
--   Paper: Carenini, Kushnir, Seth, Shapira, Testing Implies Distance Estimation with Polynomial Loss (STOC 2027 submission #583), proof of Theorem 2, pp. 16-17 (The algorithm; Correctness for n > N_0; Query complexity).

import Definitions.hex_0a.hex_66.Def_TestingEstimation_Dense_CSP

noncomputable section
open TestingEstimation.Dense
attribute [local instance] Classical.propDecidable

namespace TestingEstimation.Dense.Main

theorem procedure_of_queries {n : ℕ} {α : Type} (R : Type) [Fintype R] [Nonempty R]
    (S : R → Finset (Edge n)) (out : R → Graph n → α)
    (hloc : ∀ r (G G' : Graph n), (∀ e ∈ S r, G e = G' e) → out r G = out r G') :
    ∃ A : Procedure n α,
      (∀ (G : Graph n) (event : α → Prop),
        probability A G event = mean (fun r => if event (out r G) then (1:ℝ) else 0)) ∧
      (∀ (G : Graph n) (i : Fin A.seeds), ∃ r, ((A.tree i).queries G : ℝ) ≤ (S r).card) := by sorry

end TestingEstimation.Dense.Main
