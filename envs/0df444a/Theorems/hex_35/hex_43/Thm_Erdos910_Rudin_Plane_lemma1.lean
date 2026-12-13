-- Prove2me | Theorems.hex_35.hex_43.Thm_Erdos910_Rudin_Plane_lemma1
-- name    : Erdos910.Rudin.Plane.lemma1
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:26:45.333743+00:00
-- url     : https://prove2.me/theorems/3543efed-c9de-51cf-8a27-badeb655bf0c
-- title:
--   Rudin's Lemma 1
-- statement:
--   Here $I$ is Rudin's indecomposable continuum in the plane, the intersection of the nested chains of 2-cells $\Gamma_0, \Gamma_1, \dots$ (`Q.I`), and $a, b, c$ are its three special points. $K$ *shrinks away from* $S$ (`ShrinksAway S K`) if every $U \in G(S)$ contains some $V \in G(S)$ with $S \cap V \cap K = \emptyset$. Let $S$ be a separator of $I$ and $\mathcal K$ a countable family of sets, each of which is a composant of $I$ or shrinks away from $S$. Then some point of $S$ lies in no member of $\mathcal K$:
--   $$\exists x \in S\ \ \forall K \in \mathcal K:\ x \notin K.$$
--
--   _Role:_ Lemma 1 of Rudin's paper; it lets the induction add a point of every separator to $M$.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/Problem910/Rudin/Continuum/Prep.lean#L32-L109

import Mathlib
import Definitions.hex_fa.hex_7d.Def_Rudin_Continuum_Strips
import Definitions.hex_dc.hex_cb.Def_Rudin_Continuum_Subcontinua

open Set Metric Topology
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.Plane
open Erdos910.Rudin.Chains
open Erdos910.Rudin.RudinSeq(Section)
open Erdos910.Rudin.RudinSeq.Section(IsStrip)

theorem Erdos910.Rudin.Plane.lemma1 {S : Set E} (hS : IsSeparator Q.I S) {𝒦 : Set (Set E)} (h𝒦 : 𝒦.Countable)
    (hK : ∀ K ∈ 𝒦, (∃ p ∈ Q.I, K = composant Q.I p) ∨ Q.ShrinksAway S K) :
    ∃ x ∈ S, ∀ K ∈ 𝒦, x ∉ K := by sorry
