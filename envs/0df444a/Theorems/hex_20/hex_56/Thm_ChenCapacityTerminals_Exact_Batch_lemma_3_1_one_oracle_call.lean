-- Prove2me | Theorems.hex_20.hex_56.Thm_ChenCapacityTerminals_Exact_Batch_lemma_3_1_one_oracle_call
-- name    : ChenCapacityTerminals.Exact.Batch.lemma_3_1_one_oracle_call
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T13:48:46.322103+00:00
-- url     : https://prove2.me/theorems/2056e145-e112-568d-869e-0744e7b73f8a
-- title:
--   Lemma 3.1 via one exact oracle call: the supersink shore is an enclosure with all three properties
-- statement:
--   This is Lemma 3.1 of the source (One group of terminals, following [Qua26]) together with its final sentence, "A single fixed-pair flow finds such a $B$", with the flow call made by a lawful exact oracle. The proof constructs the flow network: "Add a supersink $z$ and arcs $t\to z$ of capacity $U$ for all $t\in J$."
--
--   Let $O$ be a lawful exact oracle, let $G$ be a valid directed network on $V$ with root $r\in V$, let $J\subseteq V\setminus\{r\}$ be a group of terminals, let $U>0$, and let $z\notin V$ be a fresh vertex. Let $D$ be $G$ together with $z$ and an arc $t\to z$ of capacity $U$ for each $t\in J$. Let $B$ be the shore returned by $O$ on the query $(D,r,z)$, with $z$ removed. Then $(D,r,z)$ is a valid query, and $B$ minimizes
--   $$
--   f(X)-U\,|J\cap X|\qquad\text{over all } X\subseteq V\setminus\{r\}\text{, including the empty set.}
--   $$
--   Moreover:
--   1. every $t\in J\setminus B$ has $r$-to-$t$ minimum-cut value at least $U$;
--   2. every $t\in J\cap B$ has a minimum $r$-to-$t$ sink side contained in $B$;
--   3. $f(B)\le U|J\cap B|$, and if $G$ is conditioned at rate $\eta>0$ for the masses $b$, then $b(B)\le (U/\eta)\,|J\cap B|$.
--
--   **Formalization Note.** $D$ is `enclosureNetwork G J U z`, the minimizer property is the mission predicate `Enclosure`, and conditioning is `Conditioned`.
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Lemma 3.1 (One group of terminals, following [Qua26]), items 1-3 and 'A single fixed-pair flow finds such a B'; proof: 'Add a supersink z and arcs t -> z of capacity U for all t in J.'

import Definitions.hex_ba.hex_c3.Def_ChenCapacityTerminals_Exact_Specifications

set_option autoImplicit false

open ChenCapacityTerminals.Exact

open Finset

namespace ChenCapacityTerminals.Exact.Batch

theorem lemma_3_1_one_oracle_call (O : ExactQuery → ExactAnswer) (hO : LawfulExactOracle O)
    (G : Network) (hG : G.Valid) (r : ℕ) (hr : r ∈ G.vertices)
    (J : Finset ℕ) (hJ : J ⊆ G.vertices \ {r}) (U : ℝ) (hU : 0 < U)
    (z : ℕ) (hz : z ∉ G.vertices) (b : ℕ → ℕ) :
    -- one fixed-pair oracle call r → z in the supersink network D + {t → z : t ∈ J} ...
    let B : Finset ℕ := (O ⟨enclosureNetwork G J U z, r, z⟩).shore.erase z
    -- ... is a valid query whose shore, without z, is an enclosure B (Lemma 3.1):
    (⟨enclosureNetwork G J U z, r, z⟩ : ExactQuery).Valid ∧
    Enclosure G r J U B ∧
    -- 1. every t ∈ J \ B has r-to-t minimum-cut value at least U
    (∀ t ∈ J \ B, ∀ X, PairSide G r t X → U ≤ cut G X) ∧
    -- 2. every t ∈ J ∩ B has a minimum r-to-t sink side contained in B
    (∀ t ∈ J ∩ B, ∃ X, OptimalPair G r t X ∧ X ⊆ B) ∧
    -- 3. f(B) ≤ U |J ∩ B|, and b(B) ≤ (U/η) |J ∩ B| when G is conditioned at rate η
    cut G B ≤ U * (J ∩ B).card ∧
    (∀ η : ℝ, 0 < η → Conditioned G r b η → (mass b B : ℝ) ≤ U / η * (J ∩ B).card) := by sorry

end ChenCapacityTerminals.Exact.Batch
