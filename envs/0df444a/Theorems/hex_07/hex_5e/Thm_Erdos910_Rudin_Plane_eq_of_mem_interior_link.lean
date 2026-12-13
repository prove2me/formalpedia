-- Prove2me | Theorems.hex_07.hex_5e.Thm_Erdos910_Rudin_Plane_eq_of_mem_interior_link
-- name    : Erdos910.Rudin.Plane.eq_of_mem_interior_link
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:25:48.621061+00:00
-- url     : https://prove2.me/theorems/075e4ea8-f408-5b01-a5cb-31aa010926a5
-- title:
--   Interior points of a link lie in no other link
-- statement:
--   Here $I$ is Rudin's indecomposable continuum in the plane, the intersection of the nested chains of 2-cells $\Gamma_0, \Gamma_1, \dots$ (`Q.I`), and $a, b, c$ are its three special points. If $z$ is in the interior of the link $L_l$ of $\Gamma_k$ and also in the link $L_{l'}$, then
--   $$l' = l.$$
--
--   _Role:_ links of the chains overlap only on their boundaries.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/Problem910/Rudin/Continuum/GNonempty.lean#L32-L70

import Mathlib
import Definitions.hex_37.hex_e4.Def_Rudin_Continuum_Chart

open Set Metric Topology
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.Plane
open Erdos910.Rudin.Chains
open Erdos910.Rudin.RudinSeq(Section)

theorem Erdos910.Rudin.Plane.eq_of_mem_interior_link {k l l' : ℕ} (hl : l < (stage k).L) (hl' : l' < (stage k).L)
    {z : E} (hz : z ∈ interior ((Q.Γ k).link l)) (hz' : z ∈ (Q.Γ k).link l') : l' = l := by sorry
