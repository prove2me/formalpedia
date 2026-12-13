-- Prove2me | Theorems.hex_16.hex_5b.Thm_Erdos910_Rudin_Plane_exists_piece_mem
-- name    : Erdos910.Rudin.Plane.exists_piece_mem
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:25:38.682789+00:00
-- url     : https://prove2.me/theorems/165be438-51b6-5688-960b-e55f74416f13
-- title:
--   Every point of a section lies in a piece section
-- statement:
--   Here $I$ is Rudin's indecomposable continuum in the plane, the intersection of the nested chains of 2-cells $\Gamma_0, \Gamma_1, \dots$ (`Q.I`), and $a, b, c$ are its three special points. The *chart* of a block of links $[a, b]$ of stage $s$ describes how stage $s + d$ passes over $[a, b]$: as finitely many *pieces* (`pieces`), each a block of links $[c, e]$ of stage $s + d$ with an affine map $(x, y) \mapsto (\alpha + \sigma x / P,\ \beta + \sigma y / P)$, $\sigma = \pm 1$, into the coordinates of stage $s$ (`Piece`, `hor`, `hgt`). The set of heights a piece covers is $J$. For a section $V$, a depth $d$ and $q \in V$, some piece of the chart of $V$ at depth $d$ has $q$ in its section (`pieceSection`).
--
--   _Role:_ piece sections cover a section.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/Problem910/Rudin/Continuum/DisjointStrips.lean#L355-L386

import Mathlib
import Definitions.hex_fa.hex_7d.Def_Rudin_Continuum_Strips

open Set Metric Topology
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.Plane
open Erdos910.Rudin.Chains
open Erdos910.Rudin.RudinSeq(Section)

theorem Erdos910.Rudin.Plane.exists_piece_mem (V : Section Q) (d : ℕ) {q : E} (hq : q ∈ V.carrier) :
    ∃ pc ∈ pieces (base planeHomeomorph) (V.k + 1) V.i (V.j + 1) d,
      ∀ h : IsPiece (base planeHomeomorph) (V.k + 1) d V.i (V.j + 1) pc,
        q ∈ (pieceSection V h).carrier := by sorry
