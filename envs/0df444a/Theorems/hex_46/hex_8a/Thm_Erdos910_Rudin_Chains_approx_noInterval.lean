-- Prove2me | Theorems.hex_46.hex_8a.Thm_Erdos910_Rudin_Chains_approx_noInterval
-- name    : Erdos910.Rudin.Chains.approx_noInterval
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:24:40.622004+00:00
-- url     : https://prove2.me/theorems/468aacba-d3a8-536a-8ff9-5c4229933697
-- title:
--   Approximations contain only short vertical intervals
-- statement:
--   For every $d$ and $s$, if $x$ lies in a run of stage $s$ and $\{x\} \times [y_1, y_2]$ is contained in the $d$-th approximation (stage $s + d$ in the coordinates of stage $s$, `approx`), then
--   $$y_2 - y_1 \le 6^{-d}.$$
--
--   _Role:_ shows that $I$ is nowhere locally connected in the vertical direction.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/Problem910/Rudin/Continuum/Product.lean#L322-L342

import Mathlib
import Definitions.hex_ae.hex_59.Def_Rudin_Continuum_Product

open Set Metric Topology Fin.CommRing
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.Chains
variable {E : Type} [MetricSpace E] (S₀ : Stage E)

theorem Erdos910.Rudin.Chains.approx_noInterval (d : ℕ) : ∀ s x y₁ y₂, Good (stages S₀ s).L (stages S₀ s).m x →
    (∀ y ∈ Icc y₁ y₂, (x, y) ∈ approx S₀ s d) → y₂ - y₁ ≤ (1 / 6 : ℝ) ^ d := by sorry
