-- Prove2me | Theorems.hex_12.hex_e9.Thm_Erdos910_Rudin_Plane_Box_Ok_reg_eq
-- name    : Erdos910.Rudin.Plane.Box.Ok.reg_eq
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:26:27.708615+00:00
-- url     : https://prove2.me/theorems/12e95f42-9217-5f3d-bb48-bc0d3838aa19
-- title:
--   A box is open in I
-- statement:
--   Here $I$ is Rudin's indecomposable continuum in the plane, the intersection of the nested chains of 2-cells $\Gamma_0, \Gamma_1, \dots$ (`Q.I`), and $a, b, c$ are its three special points. A *box* $(a, b) \times C$ in the coordinates of a section $U$ (`Box`) is the region $\varphi_k((a,b) \times C)$, where $i < a < b < j+1$ and $C$ is relatively open in $H_U$ (`Ok`). Its ends are $\varphi_k(\{a\} \times C)$ and $\varphi_k(\{b\} \times C)$, and it is in $G(S)$ (`GB`) when $S$ misses its ends and the box minus $S$ splits into two disjoint sets, open in $I$, whose closures contain the left and the right end. For a box $\beta$ inside $U$ there is an open set $O$ with
--   $$\varphi_k\big((a, b) \times C\big) = I \cap O.$$
--
--   _Role:_ boxes are relatively open in $I$.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/Problem910/Rudin/Continuum/Boxes.lean#L202-L218

import Mathlib
import Definitions.hex_e1.hex_f1.Def_Rudin_Continuum_Boxes

open Set Metric Topology
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.Plane
open Erdos910.Rudin.Chains
open Erdos910.Rudin.RudinSeq(Section)
open Erdos910.Rudin.Plane.Box
variable (U : Section Q) (β : Box)
variable {U β}

theorem Erdos910.Rudin.Plane.Box.Ok.reg_eq (h : β.Ok U) : ∃ O, IsOpen O ∧ β.reg U = Q.I ∩ O := by sorry
