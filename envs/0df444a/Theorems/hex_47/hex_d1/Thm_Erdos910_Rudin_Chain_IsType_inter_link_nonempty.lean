-- Prove2me | Theorems.hex_47.hex_d1.Thm_Erdos910_Rudin_Chain_IsType_inter_link_nonempty
-- name    : Erdos910.Rudin.Chain.IsType.inter_link_nonempty
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:23:36.540456+00:00
-- url     : https://prove2.me/theorems/47d19df4-169c-5e48-9a95-5aa401dcb8b2
-- title:
--   A connected set joining the ends of a chain meets every link
-- statement:
--   Let $\Gamma$ be a chain of type $(x, y, z)$ (`IsType`: the two end links contain $x$ and $z$ in their interiors and $y$ lies in the interior of a middle link). If $C \subseteq \Gamma^*$ is preconnected and contains $x$ and $z$, then $C$ meets every link of $\Gamma$.
--
--   A chain $\Gamma$ of 2-cells (`Chain`, Rudin 1.1) is a finite sequence of links $L_0, \dots, L_{n-1}$ in which consecutive links meet in an arc and non-consecutive links are disjoint; $\Gamma^*$ is the union of the links.
--
--   _Role:_ used to show that subcontinua containing two special points are all of $I$.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/Problem910/Rudin/Continuum/Indec.lean#L152-L163

import Mathlib
import Definitions.hex_1c.hex_df.Def_Rudin_Continuum_Indec

open Set Metric Topology
open Erdos910
open Erdos910.Rudin
variable {E : Type} [MetricSpace E]
open Erdos910.Rudin.Chain
variable (Γ : Chain E)
variable {Γ}

theorem Erdos910.Rudin.Chain.IsType.inter_link_nonempty {x y z : E} (h : Γ.IsType x y z) {C : Set E}
    (hC : IsPreconnected C) (hCs : C ⊆ Γ.star) (hx : x ∈ C) (hz : z ∈ C) {k : ℕ}
    (hk : k < Γ.len) : (C ∩ Γ.link k).Nonempty := by sorry
