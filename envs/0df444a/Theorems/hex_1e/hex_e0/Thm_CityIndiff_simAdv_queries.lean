-- Prove2me | Theorems.hex_1e.hex_e0.Thm_CityIndiff_simAdv_queries
-- name    : CityIndiff.simAdv_queries
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-07T22:14:51.901481+00:00
-- url     : https://prove2.me/theorems/1ee025fc-ecba-5e8c-a1b7-67ece5cf0f35
-- title:
--   Query complexity of the transformed adversary
-- statement:
--   For every simulator $S$ and single-stage adversary $A$: if every invocation of $S$ makes at most $q_S$ random-oracle queries and every invocation of $A$ makes at most $q_A$ queries (to the construction and primitive interfaces together), then every invocation of the transformed adversary $A^S$ (`simAdv S A`) makes at most $q_A\cdot\max(q_S,1)$ random-oracle queries on every execution path.
-- source:
--   U. Maurer, R. Renner, C. Holenstein, Indifferentiability, impossibility results on reductions, and applications to the random oracle methodology, TCC 2004, https://eprint.iacr.org/2003/161 (resource translation in the composition theorem); J.-S. Coron, Y. Dodis, C. Malinaud, P. Puniya, Merkle-Damgård revisited: how to construct a hash function, CRYPTO 2005, https://cs.nyu.edu/~dodis/ps/merkle.pdf (Theorem 2.1)

import Mathlib
import Definitions.hex_36.hex_bf.Def_CityIndiff

open CityIndiff

/-- **Resources of the transformed adversary.** If every simulator invocation makes at
most `qS` random-oracle queries and every invocation of `A` makes at most `qa` queries,
then every invocation of `simAdv S A` makes at most `qa * max qS 1` random-oracle
queries. -/
theorem CityIndiff.simAdv_queries {X Y M Z GQ GR : Type} (S : Sim X Y M Z)
    (A : GAdv (M ⊕ X) (Z ⊕ Y) GQ GR) (qS qa : ℕ)
    (hS : ∀ ω st x, (S.step ω st x).depthLE qS)
    (hA : ∀ ω st g, (A.step ω st g).depthLE qa) :
    ∀ ω st g, ((simAdv S A).step ω st g).depthLE (qa * max qS 1) := by sorry
