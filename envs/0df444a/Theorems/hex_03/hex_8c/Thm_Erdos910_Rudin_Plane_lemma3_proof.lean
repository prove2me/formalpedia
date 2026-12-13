-- Prove2me | Theorems.hex_03.hex_8c.Thm_Erdos910_Rudin_Plane_lemma3_proof
-- name    : Erdos910.Rudin.Plane.lemma3_proof
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:27:47.269086+00:00
-- url     : https://prove2.me/theorems/038c75bf-56e3-5392-bb2c-7ec0ee66214a
-- title:
--   Rudin's Lemma 3
-- statement:
--   Here $I$ is Rudin's indecomposable continuum in the plane, the intersection of the nested chains of 2-cells $\Gamma_0, \Gamma_1, \dots$ (`Q.I`), and $a, b, c$ are its three special points. $G(S)$ is the set of sections $U$ such that $S$ misses the ends of $U$ and $U \setminus S$ is the union of two disjoint sets, open in $I$, whose closures contain the two ends of $U$ (`G`, Rudin 1.4 (e)). Let $B \subseteq I$, let $A \cup B$ be countable, let no composant meet both $A$ and $B$, let $B \not\subseteq \{a, b, c\}$, and assume (2): every section $W$ meeting $B$ has a strip $X \in G(S)$ for some separator $S$ missing $A$ such that every member of $G(S)$ meets $B$. Then there is a separator $T$ of $I$ missing $A$ such that for every separator $S$ missing $B$, every $U \in G(S)$ contains some $V \in G(S)$ with
--   $$V \subseteq U \quad\text{and}\quad V \cap S \cap T = \emptyset.$$
--
--   _Role:_ Lemma 3 of Rudin's paper, used in Case 2(i) of the induction.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/Problem910/Rudin/Continuum/Lemma3.lean#L307-L368

import Mathlib
import Definitions.hex_01.hex_71.Def_Rudin_Continuum_Lemma3

open Set Metric Topology
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.Plane
open Erdos910.Rudin.Chains
open Erdos910.Rudin.RudinSeq(Section)
set_option linter.unusedSectionVars false

theorem Erdos910.Rudin.Plane.lemma3_proof {A B : Set E} (hB : B ⊆ Q.I)
    (hcomp : ∀ p, ¬ ((composant Q.I p ∩ A).Nonempty ∧ (composant Q.I p ∩ B).Nonempty))
    (hc : (A ∪ B).Countable) (hbad : (B \ Q.bad).Nonempty)
    (h2 : ∀ W : Section Q, (W.carrier ∩ B).Nonempty → ∃ (X : Section Q) (S : Set E),
      X.IsStrip W ∧ IsSeparator Q.I S ∧ Disjoint S A ∧ X ∈ Q.G S ∧
      ∀ U ∈ Q.G S, (U.carrier ∩ B).Nonempty) :
    ∃ T, IsSeparator Q.I T ∧ Disjoint T A ∧
      ∀ S, IsSeparator Q.I S → Disjoint S B →
        ∀ U ∈ Q.G S, ∃ V ∈ Q.G S, V.carrier ⊆ U.carrier ∧ V.carrier ∩ S ∩ T = ∅ := by sorry
