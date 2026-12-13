-- Prove2me | Theorems.hex_0d.hex_a0.Thm_Erdos910_Rudin_Plane_coords_of_le
-- name    : Erdos910.Rudin.Plane.coords_of_le
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:25:30.359676+00:00
-- url     : https://prove2.me/theorems/0da06834-db27-50fd-989a-c6c978abb5d8
-- title:
--   Coordinates of a fine section inside a coarse one
-- statement:
--   Here $I$ is Rudin's indecomposable continuum in the plane, the intersection of the nested chains of 2-cells $\Gamma_0, \Gamma_1, \dots$ (`Q.I`), and $a, b, c$ are its three special points. The *chart* of a block of links $[a, b]$ of stage $s$ describes how stage $s + d$ passes over $[a, b]$: as finitely many *pieces* (`pieces`), each a block of links $[c, e]$ of stage $s + d$ with an affine map $(x, y) \mapsto (\alpha + \sigma x / P,\ \beta + \sigma y / P)$, $\sigma = \pm 1$, into the coordinates of stage $s$ (`Piece`, `hor`, `hgt`). The set of heights a piece covers is $J$. Let $W, V$ be sections with $V$ taken $d$ stages later than $W$, $x \in (i_V, j_V + 1)$, $y \in H_V$ and $\varphi_V(x, y) \in W$. Then some piece $pc$ of the chart of $W$ at depth $d$ has $x \in [c, e]$, $\mathrm{hor}(x) \in (i_W, j_W + 1)$, $\mathrm{hgt}(y) \in H_W$ and
--   $$\varphi_V(x, y) = \varphi_W\big(\mathrm{hor}(x), \mathrm{hgt}(y)\big).$$
--
--   _Role:_ changes coordinates between sections of different stages.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/Problem910/Rudin/Continuum/DisjointStrips.lean#L199-L226

import Mathlib
import Definitions.hex_fa.hex_7d.Def_Rudin_Continuum_Strips

open Set Metric Topology
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.Plane
open Erdos910.Rudin.Chains
open Erdos910.Rudin.RudinSeq(Section)

theorem Erdos910.Rudin.Plane.coords_of_le {W V : Section Q} {d : ℕ} (hd : V.k = W.k + d) {x y : ℝ}
    (hx : x ∈ Ioo (V.i : ℝ) (V.j + 1)) (hy : y ∈ heights V)
    (hW : (stage V.k).φ (x, y) ∈ W.carrier) :
    ∃ pc ∈ pieces (base planeHomeomorph) (W.k + 1) W.i (W.j + 1) d,
      x ∈ Icc (pc.c : ℝ) pc.e ∧ pc.hor x ∈ Ioo (W.i : ℝ) (W.j + 1) ∧ pc.hgt y ∈ heights W ∧
      (stage V.k).φ (x, y) = (stage W.k).φ (pc.hor x, pc.hgt y) := by sorry
