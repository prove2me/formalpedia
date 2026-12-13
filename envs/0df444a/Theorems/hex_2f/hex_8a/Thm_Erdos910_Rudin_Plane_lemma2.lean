-- Prove2me | Theorems.hex_2f.hex_8a.Thm_Erdos910_Rudin_Plane_lemma2
-- name    : Erdos910.Rudin.Plane.lemma2
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:26:47.715579+00:00
-- url     : https://prove2.me/theorems/2f8a1930-b271-5d56-bd78-b33e617c15a9
-- title:
--   Rudin's Lemma 2
-- statement:
--   Here $I$ is Rudin's indecomposable continuum in the plane, the intersection of the nested chains of 2-cells $\Gamma_0, \Gamma_1, \dots$ (`Q.I`), and $a, b, c$ are its three special points. A *strip* of a section $U$ is a subsection whose ends lie in the ends of $U$ (`IsStrip`, Rudin 1.4 (d)). $K$ *shrinks away from* $S$ (`ShrinksAway S K`) if every $U \in G(S)$ contains some $V \in G(S)$ with $S \cap V \cap K = \emptyset$. Let $S$ be a set and $K$ a subset of a section $V$ such that every strip of $V$ has a strip $Y$ with $Y \cap K \cap S = \emptyset$. Then $K$ shrinks away from $S$. (That $S$ separates $I$ is not needed.)
--
--   _Role:_ Lemma 2 of Rudin's paper.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/Problem910/Rudin/Continuum/Prep.lean#L111-L158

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

theorem Erdos910.Rudin.Plane.lemma2 {S K : Set E} {V : Section Q} (hKV : K ⊆ V.carrier)
    (hstrip : ∀ X : Section Q, X.IsStrip V →
      ∃ Y : Section Q, Y.IsStrip X ∧ Y.carrier ∩ K ∩ S = ∅) :
    Q.ShrinksAway S K := by sorry
