-- Prove2me | Theorems.hex_40.hex_ca.Thm_Moise_totally_disconnected_not_separates_open_plane
-- name    : Moise.totally_disconnected_not_separates_open_plane
-- status  : Open
-- author  : @wojtek_politarczyk
-- created : 2026-12-16T22:55:29.755849+00:00
-- url     : https://prove2.me/theorems/40cae30f-899e-5593-801a-53121134cd75
-- title:
--   Totally disconnected compact sets do not separate connected open sets in $\mathbb{R}^2$
-- statement:
--   Let $M \subseteq \mathbb{R}^2$ be a compact, totally disconnected set, and let $U \subseteq \mathbb{R}^2$ be a connected open set containing $M$. Then $U \setminus M$ is connected.
-- source:
--   E. E. Moise, Geometric Topology in Dimensions 2 and 3, Springer GTM 47, 1977, Chapter 13, Theorem 4, p. 93.

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Connected.TotallyDisconnected

namespace Moise

theorem totally_disconnected_not_separates_open_plane
    (M U : Set (EuclideanSpace ℝ (Fin 2)))
    (hM_comp : IsCompact M) (hM_disc : IsTotallyDisconnected M)
    (hU_open : IsOpen U) (hU_conn : _root_.IsConnected U) (hMU : M ⊆ U) :
    _root_.IsConnected (U \ M) := by sorry

end Moise
