-- Prove2me | Theorems.hex_1e.hex_7e.Thm_Erdos910_Rudin_Plane_strip_arc
-- name    : Erdos910.Rudin.Plane.strip_arc
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:25:16.296054+00:00
-- url     : https://prove2.me/theorems/1e7e4dd7-4b92-5df3-acbf-c9e7627f94b9
-- title:
--   The arcs of a strip
-- statement:
--   Here $I$ is Rudin's indecomposable continuum in the plane, the intersection of the nested chains of 2-cells $\Gamma_0, \Gamma_1, \dots$ (`Q.I`), and $a, b, c$ are its three special points. A *strip* of a section $U$ is a subsection whose ends lie in the ends of $U$ (`IsStrip`, Rudin 1.4 (d)). Let $V$ be a strip of $U$ and $t \in H_U$. If some point of $\overline V$ (in $V$'s own coordinates) lies on the closure of the arc of $U$ at height $t$, then that arc lies in $V$ and its two end points lie in the two different ends of $V$.
--
--   _Role:_ strips are unions of whole horizontal arcs.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/Problem910/Rudin/Continuum/StripG.lean#L71-L131

import Mathlib
import Definitions.hex_fa.hex_7d.Def_Rudin_Continuum_Strips

open Set Metric Topology
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.Plane
open Erdos910.Rudin.Chains
open Erdos910.Rudin.RudinSeq(Section)

theorem Erdos910.Rudin.Plane.strip_arc {U V : Section Q} (hV : V.IsStrip U) {t : ℝ} (ht : t ∈ heights U)
    (h : ∃ s ∈ heights V, ∃ x ∈ Icc (V.i : ℝ) (V.j + 1), (stage V.k).φ (x, s) ∈ closure (arc U t)) :
    arc U t ⊆ V.carrier ∧
      (((stage U.k).φ ((U.i : ℝ), t) ∈ V.end0 ∧ (stage U.k).φ ((U.j : ℝ) + 1, t) ∈ V.end1) ∨
       ((stage U.k).φ ((U.i : ℝ), t) ∈ V.end1 ∧ (stage U.k).φ ((U.j : ℝ) + 1, t) ∈ V.end0)) := by sorry
