-- Prove2me | Theorems.hex_1b.hex_27.Thm_Erdos910_Rudin_Plane_pieceSection_isStrip
-- name    : Erdos910.Rudin.Plane.pieceSection_isStrip
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:25:04.907379+00:00
-- url     : https://prove2.me/theorems/1b27f98a-9c7b-5c6b-bbea-85bf0a30c69b
-- title:
--   Piece sections are strips
-- statement:
--   Here $I$ is Rudin's indecomposable continuum in the plane, the intersection of the nested chains of 2-cells $\Gamma_0, \Gamma_1, \dots$ (`Q.I`), and $a, b, c$ are its three special points. A *strip* of a section $U$ is a subsection whose ends lie in the ends of $U$ (`IsStrip`, Rudin 1.4 (d)). For every piece of the chart of a section $U$, the corresponding section (`pieceSection`) is a strip of $U$.
--
--   _Role:_ a source of strips.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/Problem910/Rudin/Continuum/Strips.lean#L277-L296

import Mathlib
import Definitions.hex_fa.hex_7d.Def_Rudin_Continuum_Strips

open Set Metric Topology
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.Plane
open Erdos910.Rudin.Chains
open Erdos910.Rudin.RudinSeq(Section)
variable (U : Section Q) {d : ℕ} {pc : Piece}
  (h : IsPiece (base planeHomeomorph) (U.k + 1) d U.i (U.j + 1) pc)
include h

theorem Erdos910.Rudin.Plane.pieceSection_isStrip : (pieceSection U h).IsStrip U := by sorry
