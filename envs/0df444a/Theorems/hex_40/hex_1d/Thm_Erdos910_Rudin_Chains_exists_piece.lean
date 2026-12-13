-- Prove2me | Theorems.hex_40.hex_1d.Thm_Erdos910_Rudin_Chains_exists_piece
-- name    : Erdos910.Rudin.Chains.exists_piece
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:24:51.18185+00:00
-- url     : https://prove2.me/theorems/401d9d44-038c-5cc8-9ffb-16dd4832d197
-- title:
--   The chart covers everything over a block
-- statement:
--   The *chart* of a block of links $[a, b]$ of stage $s$ describes how stage $s + d$ passes over $[a, b]$: as finitely many *pieces* (`pieces`), each a block of links $[c, e]$ of stage $s + d$ with an affine map $(x, y) \mapsto (\alpha + \sigma x / P,\ \beta + \sigma y / P)$, $\sigma = \pm 1$, into the coordinates of stage $s$ (`Piece`, `hor`, `hgt`). The set of heights a piece covers is $J$. Let $[a, b]$ be a block of links inside a run of stage $s$ (`RunI`). Then for every $d$, every point $p$ of the strip of stage $s + d$ whose image in stage $s$ lies over $[a, b]$ lies over one of the pieces: $p_1 \in [c, e]$ for some piece.
--
--   _Role:_ the covering half of the chart lemma.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/Problem910/Rudin/Continuum/Chart.lean#L386-L456

import Mathlib
import Definitions.hex_37.hex_e4.Def_Rudin_Continuum_Chart

open Set Metric Topology
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.Chains
variable {E : Type} [MetricSpace E] (S₀ : Stage E)
open Erdos910.Rudin.Chains.Piece
variable {S₀}

theorem Erdos910.Rudin.Chains.exists_piece {s a b : ℕ} (hab : RunI (stages S₀ s).L (stages S₀ s).m a b) :
    ∀ d, ∀ p ∈ rect (stages S₀ (s + d)).L, (comp S₀ s d p).1 ∈ Icc (a : ℝ) b →
      ∃ pc ∈ pieces S₀ s a b d, p.1 ∈ Icc (pc.c : ℝ) pc.e := by sorry
