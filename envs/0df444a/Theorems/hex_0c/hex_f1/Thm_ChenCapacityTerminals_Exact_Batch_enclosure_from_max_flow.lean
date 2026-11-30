-- Prove2me | Theorems.hex_0c.hex_f1.Thm_ChenCapacityTerminals_Exact_Batch_enclosure_from_max_flow
-- name    : ChenCapacityTerminals.Exact.Batch.enclosure_from_max_flow
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T10:51:24.018267+00:00
-- url     : https://prove2.me/theorems/0cf1bed7-a80c-5994-adf3-8f6887c45dfa
-- title:
--   Lemma 3.1: residual reachability of one maximum $r$-$z$ flow yields the minimizer $B$
-- statement:
--   This is the last sentence of Lemma 3.1 of the source, "A single fixed-pair flow finds such a $B$," made explicit on the mission's networks. It is combined with the oracle-output remark of Section 4.1: "A maximum-flow oracle returning a flow yields such a partition by residual reachability."
--
--   Let $D$ be a valid directed network on $V$ with root $r$, let $J\subseteq V\setminus\{r\}$ be a group of terminals, let $U$ be a threshold, and let $z\notin V$ be a fresh supersink. The augmented network $D_z$ is $D$ together with an arc $t\to z$ of capacity $U$ for every $t\in J$. Let $g$ be a maximum $r$-to-$z$ flow in $D_z$ of value $\operatorname{val}$. Maximum means that its value is attained by some $r$-$z$ cut of $D_z$.
--
--   Let $Z$ be the set of vertices of $D_z$ not reachable from $r$ in the residual graph of $g$. Then:
--   1. $f_{D_z}(Z)=\operatorname{val}$;
--   2. $B=Z\setminus\{z\}$ minimizes
--   $$
--   f_D(X)-U\,|J\cap X|
--   $$
--   over all subsets $X$ of the nonroots.
--
--   So $B$ satisfies the three claims of Lemma 3.1.
--
--   **Formalization Note.** $D_z$ is the mission's `enclosureNetwork G J U z`, and the minimizing property is the mission predicate `Enclosure G r J U`.
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Section 3, Lemma 3.1 ('A single fixed-pair flow finds such a B'; proof: 'Add a supersink z and arcs t -> z of capacity U') and Section 4.1 ('A maximum-flow oracle returning a flow yields such a partition by residual reachability').

import Definitions.hex_ba.hex_c3.Def_ChenCapacityTerminals_Exact_Specifications

set_option autoImplicit false

open ChenCapacityTerminals.Exact

open Finset

namespace ChenCapacityTerminals.Exact.Batch

theorem enclosure_from_max_flow (G : Network) (r : ℕ) (J : Finset ℕ) (U : ℝ) (z : ℕ)
    (hG : G.Valid) (hr : r ∈ G.vertices) (hJ : J ⊆ G.vertices \ {r}) (hz : z ∉ G.vertices)
    -- g is a flow from r to the supersink z in the augmented network D + {t → z : t ∈ J} ...
    (g : ℕ → ℕ → ℝ) (val : ℝ)
    (hb : ∀ u v, 0 ≤ g u v ∧ g u v ≤ weight (enclosureNetwork G J U z) {u} {v})
    (hc : ∀ v ∈ (enclosureNetwork G J U z).vertices, v ≠ r → v ≠ z →
      ((enclosureNetwork G J U z).vertices.sum fun u => g u v) -
        ((enclosureNetwork G J U z).vertices.sum fun w => g v w) = 0)
    (hval : ((enclosureNetwork G J U z).vertices.sum fun u => g u z) -
      ((enclosureNetwork G J U z).vertices.sum fun w => g z w) = val)
    -- ... and it is a maximum flow
    (hmax : ∃ X, PairSide (enclosureNetwork G J U z) r z X ∧ cut (enclosureNetwork G J U z) X = val) :
    -- the residual-unreachable set Z, with z removed, minimizes f(X) - U |J ∩ X|
    ∃ Z : Finset ℕ,
      (∀ v, v ∈ Z ↔ v ∈ (enclosureNetwork G J U z).vertices ∧ ¬ Relation.ReflTransGen
        (fun u w => u ∈ (enclosureNetwork G J U z).vertices ∧ w ∈ (enclosureNetwork G J U z).vertices ∧
          (g u w < weight (enclosureNetwork G J U z) {u} {w} ∨ 0 < g w u)) r v) ∧
      cut (enclosureNetwork G J U z) Z = val ∧ Enclosure G r J U (Z.erase z) := by sorry

end ChenCapacityTerminals.Exact.Batch
