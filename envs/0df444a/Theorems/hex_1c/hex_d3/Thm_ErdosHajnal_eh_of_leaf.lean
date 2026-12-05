-- Prove2me | Theorems.hex_1c.hex_d3.Thm_ErdosHajnal_eh_of_leaf
-- name    : ErdosHajnal.eh_of_leaf
-- status  : Open
-- author  : @nirsi_math
-- created : 2026-12-05T00:10:11.889161+00:00
-- url     : https://prove2.me/theorems/1cd31f54-e52b-5ea9-84db-b2022fd685c5
-- title:
--   Leaf reduction for the Erdős–Hajnal property
-- statement:
--   **Leaf reduction for the Erdős–Hajnal property.**
--
--   Let $G$ be a finite simple graph and let $v \in V(G)$ be a vertex of degree one, with unique neighbour $w$. If the graph $G-v$ obtained by deleting $v$ has the Erdős–Hajnal property, then $G$ has the Erdős–Hajnal property.
--
--   Here a graph $H$ has the **Erdős–Hajnal property** when there is $c>0$ such that every finite $H$-free graph $X$ contains a clique or an independent set of size at least $|V(X)|^c$.
--
--   This is the singleton-family specialization of Corollary 1.8 of Huang–Ju–Zhou, *Erdős–Hajnal conjecture beyond five-vertex graphs* (arXiv:2606.06258). That corollary is the Erdős–Hajnal form of the viral leaf-reduction theorem of Nguyen–Scott–Seymour, *Induced subgraph density. IV* (Theorem 1.7 and Theorem 7.8), obtained by combining it with the Bucić–Fox–Pham equivalence between the Erdős–Hajnal, polynomial Rödl, and viral properties. Taking the family $\mathcal F=\{G\}$ and deleting the same leaf in the two hypotheses gives the statement above.
--
--   The lemma is the inductive step used to prove that every graph in the class $\mathcal H$ of Nguyen–Scott–Seymour — the graphs buildable together with their complement — has the Erdős–Hajnal property: in the prime case one removes a degree-one vertex, applies the induction hypothesis to the smaller graph, and then restores the leaf.
--
--   **Formalization Note** `ErdosHajnalConjectureFor G` is the Erdős–Hajnal property of the forbidden graph $G$. The graph obtained by deleting $v$ is represented as `G.induce ({x : V | x ≠ v} : Set V)`. The hypothesis `hv` says that $v$ has a unique neighbour $w$; in particular its degree is one. The statement is the case $\mathcal F=\{G\}$, $\mathcal F_1=\mathcal F_2=G$ of Corollary 1.8.
-- source:
--   S. Huang, Y. Ju, Y. Zhou, Erdős–Hajnal conjecture beyond five-vertex graphs, arXiv:2606.06258, Corollary 1.8; T. Nguyen, A. Scott, P. Seymour, Induced subgraph density. IV. New graphs with the Erdős–Hajnal property, Transactions of the American Mathematical Society (2026), arXiv:2307.06455, Theorem 1.7 and Theorem 7.8; M. Bucić, J. Fox, H. T. Pham, Equivalence between Erdős–Hajnal and polynomial Rödl and Nikiforov conjectures, arXiv:2403.08303.

import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Definitions.hex_98.hex_b6.Def_TenChallenges_ErdosHajnal

set_option autoImplicit false

open SimpleGraph

namespace ErdosHajnal

theorem eh_of_leaf {V : Type} [Fintype V] (G : SimpleGraph V) (v : V)
    (hv : ∃ w : V, G.Adj v w ∧ ∀ u : V, G.Adj v u → u = w)
    (h : ErdosHajnalConjectureFor (G.induce ({x : V | x ≠ v} : Set V))) :
    ErdosHajnalConjectureFor G := by
  sorry

end ErdosHajnal
