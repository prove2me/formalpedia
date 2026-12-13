-- Prove2me | Theorems.hex_08.hex_eb.Thm_Erdos910_Rudin_Plane_inter_subset_of_le
-- name    : Erdos910.Rudin.Plane.inter_subset_of_le
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:25:37.721061+00:00
-- url     : https://prove2.me/theorems/08ebace5-4735-55c0-9453-89ef06b7a2af
-- title:
--   Rudin 1.5 (d) when U is the coarser section
-- statement:
--   Here $I$ is Rudin's indecomposable continuum in the plane, the intersection of the nested chains of 2-cells $\Gamma_0, \Gamma_1, \dots$ (`Q.I`), and $a, b, c$ are its three special points. A *strip* of a section $U$ is a subsection whose ends lie in the ends of $U$ (`IsStrip`, Rudin 1.4 (d)). Let $U, V$ be sections with $U$ taken at an earlier (or the same) stage than $V$, $Y$ a strip of $V$ and $Z$ a strip of $U$ such that every strip of $Z$ meets $Y$. Then
--   $$Z \cap V \subseteq Y.$$
--
--   _Role:_ one of the two cases of Rudin 1.5 (d).
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/Problem910/Rudin/Continuum/DisjointStrips.lean#L238-L292

import Mathlib
import Definitions.hex_fa.hex_7d.Def_Rudin_Continuum_Strips

open Set Metric Topology
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.Plane
open Erdos910.Rudin.Chains
open Erdos910.Rudin.RudinSeq(Section)

theorem Erdos910.Rudin.Plane.inter_subset_of_le {U V Y Z : Section Q} (hk : U.k ≤ V.k) (hY : Y.IsStrip V)
    (hZ : Z.IsStrip U)
    (hmeet : ∀ Z' : Section Q, Z'.IsStrip Z → (Z'.carrier ∩ Y.carrier).Nonempty) :
    Z.carrier ∩ V.carrier ⊆ Y.carrier := by sorry
