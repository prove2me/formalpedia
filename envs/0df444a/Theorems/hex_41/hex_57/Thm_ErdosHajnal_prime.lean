-- Prove2me | Theorems.hex_41.hex_57.Thm_ErdosHajnal_prime
-- name    : ErdosHajnal.prime
-- status  : Open
-- author  : @nirsi_math
-- created : 2026-12-04T17:21:39.819026+00:00
-- url     : https://prove2.me/theorems/4157f8de-e918-5211-8ad0-65446dfcea94
-- title:
--   Erdős–Hajnal for prime graphs
-- statement:
--   **Erdős–Hajnal for prime graphs.**
--
--   Let $G$ be a finite simple graph. A set $M\subseteq V(G)$ is a **module** if every vertex outside $M$ is either adjacent to every vertex of $M$ or to none of them; $G$ is **prime** if every module of $G$ is empty, all of $V(G)$, or a singleton.
--
--   The theorem states that every prime graph has the Erdős–Hajnal property: there is $c>0$ such that every finite $G$-free graph contains a clique or an independent set of size at least $|V(G)|^c$.
--
--   This is the open core of the Erdős–Hajnal conjecture. By the substitution theorem of Alon, Pach and Solymosi, every graph is a substitution instance of a prime graph, so the conjecture is equivalent to its restriction to prime graphs. All graphs with at most two vertices are prime, so the statement includes the base cases of the substitution induction.
--
--   **Formalization Note** `ErdosHajnal.IsPrimeGraph G` says that every module of $G$ is empty, the whole vertex set, or a singleton. `ErdosHajnalConjectureFor G` is the Erdős–Hajnal property of the forbidden graph $G$.
-- source:
--   N. Alon, J. Pach, J. Solymosi, Ramsey-type theorems with forbidden subgraphs, Combinatorica 21 (2001), 155–170, Theorem 1.1; M. Chudnovsky, The Erdős–Hajnal conjecture—a survey, J. Graph Theory 75 (2014), 178–190, Section 2; T. Nguyen, A. Scott, P. Seymour, Induced subgraph density. IV. New graphs with the Erdős–Hajnal property, arXiv:2307.06455: 'it is enough to show that every prime graph satisfies the Erdős–Hajnal conjecture'.

import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Definitions.hex_98.hex_b6.Def_TenChallenges_ErdosHajnal
import Definitions.hex_62.hex_ca.Def_ErdosHajnal_Prime

set_option autoImplicit false

open SimpleGraph

namespace ErdosHajnal

theorem prime {V : Type} [Fintype V] (G : SimpleGraph V) (h : IsPrimeGraph G) :
    ErdosHajnalConjectureFor G := by
  sorry

end ErdosHajnal
