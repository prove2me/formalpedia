-- Prove2me | Theorems.hex_39.hex_d0.Thm_Erdos910_Rudin_Plane_case2ii_proof
-- name    : Erdos910.Rudin.Plane.case2ii_proof
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:28:00.671305+00:00
-- url     : https://prove2.me/theorems/39d0a845-32dd-5669-8e9f-900e174ae79e
-- title:
--   Case 2(ii) of Rudin's induction
-- statement:
--   Here $I$ is Rudin's indecomposable continuum in the plane, the intersection of the nested chains of 2-cells $\Gamma_0, \Gamma_1, \dots$ (`Q.I`), and $a, b, c$ are its three special points. $G(S)$ is the set of sections $U$ such that $S$ misses the ends of $U$ and $U \setminus S$ is the union of two disjoint sets, open in $I$, whose closures contain the two ends of $U$ (`G`, Rudin 1.4 (e)). $K$ *shrinks away from* $S$ (`ShrinksAway S K`) if every $U \in G(S)$ contains some $V \in G(S)$ with $S \cap V \cap K = \emptyset$. Let $B \subseteq I$ and $W$ a section such that for every strip $X$ of $W$ and every separator $S$ missing $A$ with $X \in G(S)$, some $U \in G(S)$ is disjoint from $B$. Then for every separator $S$ with property (2) of Lemma 4 (`Lemma4Prop`) that misses $A$,
--   $$W \cap \overline B \text{ shrinks away from } S.$$
--
--   _Role:_ Case 2(ii) of §3 of Rudin's paper.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/Problem910/Rudin/Continuum/Case2ii.lean#L45-L186

import Mathlib
import Definitions.hex_ba.hex_f2.Def_Rudin_Continuum_Case2Tools

open Set Metric Topology
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.Plane
open Erdos910.Rudin.Chains
open Erdos910.Rudin.RudinSeq(Section)

theorem Erdos910.Rudin.Plane.case2ii_proof {A B : Set E} (hB : B ⊆ Q.I) (W : Section Q)
    (hW : ∀ (X : Section Q) (S : Set E), X.IsStrip W → IsSeparator Q.I S → Disjoint S A →
      X ∈ Q.G S → ∃ U ∈ Q.G S, Disjoint U.carrier B)
    {S : Set E} (hS : IsSeparator Q.I S) (hS4 : Q.Lemma4Prop S) (hSA : Disjoint S A) :
    Q.ShrinksAway S (W.carrier ∩ closure B) := by sorry
