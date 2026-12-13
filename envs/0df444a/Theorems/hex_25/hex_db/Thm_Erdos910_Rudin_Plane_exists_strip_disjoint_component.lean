-- Prove2me | Theorems.hex_25.hex_db.Thm_Erdos910_Rudin_Plane_exists_strip_disjoint_component
-- name    : Erdos910.Rudin.Plane.exists_strip_disjoint_component
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:25:15.689645+00:00
-- url     : https://prove2.me/theorems/25db4e0b-705f-5110-859f-18e9c4994c84
-- title:
--   A strip missing a component of another section
-- statement:
--   Here $I$ is Rudin's indecomposable continuum in the plane, the intersection of the nested chains of 2-cells $\Gamma_0, \Gamma_1, \dots$ (`Q.I`), and $a, b, c$ are its three special points. A *strip* of a section $U$ is a subsection whose ends lie in the ends of $U$ (`IsStrip`, Rudin 1.4 (d)). For sections $U, W$ and $x \in W$, there is a strip $V$ of $U$ disjoint from the connected component of $W$ containing $x$.
--
--   _Role:_ used for Lemma 2 and 1.5 (b).
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/Problem910/Rudin/Continuum/Strips.lean#L414-L435

import Mathlib
import Definitions.hex_fa.hex_7d.Def_Rudin_Continuum_Strips

open Set Metric Topology
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.Plane
open Erdos910.Rudin.Chains
open Erdos910.Rudin.RudinSeq(Section)

theorem Erdos910.Rudin.Plane.exists_strip_disjoint_component (U W : Section Q) {x : E} (hx : x ∈ W.carrier) :
    ∃ V : Section Q, V.IsStrip U ∧ Disjoint V.carrier (connectedComponentIn W.carrier x) := by sorry
