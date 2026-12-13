-- Prove2me | Theorems.hex_06.hex_5c.Thm_Erdos910_Rudin_Chains_J_child_subset
-- name    : Erdos910.Rudin.Chains.J_child_subset
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:24:53.378421+00:00
-- url     : https://prove2.me/theorems/065cc5d9-c5fa-5e2d-b238-e2ddbe748ef0
-- title:
--   Children of a piece cover fewer heights
-- statement:
--   The *chart* of a block of links $[a, b]$ of stage $s$ describes how stage $s + d$ passes over $[a, b]$: as finitely many *pieces* (`pieces`), each a block of links $[c, e]$ of stage $s + d$ with an affine map $(x, y) \mapsto (\alpha + \sigma x / P,\ \beta + \sigma y / P)$, $\sigma = \pm 1$, into the coordinates of stage $s$ (`Piece`, `hor`, `hgt`). The set of heights a piece covers is $J$. If $ch$ is a child of the piece $pc$ at the next stage (`children`), then
--   $$J(ch) \subseteq J(pc).$$
--
--   _Role:_ the heights of pieces form a nested tree.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/Problem910/Rudin/Continuum/Chart.lean#L595-L605

import Mathlib
import Definitions.hex_37.hex_e4.Def_Rudin_Continuum_Chart

open Set Metric Topology
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.Chains
variable {E : Type} [MetricSpace E] (S₀ : Stage E)
open Erdos910.Rudin.Chains.Piece
variable {S₀}

theorem Erdos910.Rudin.Chains.J_child_subset (n : ℕ) {pc ch : Piece} (hch : ch ∈ children S₀ n pc) : ch.J ⊆ pc.J := by sorry
