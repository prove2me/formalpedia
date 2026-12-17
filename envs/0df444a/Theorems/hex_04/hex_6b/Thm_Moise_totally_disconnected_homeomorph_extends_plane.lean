-- Prove2me | Theorems.hex_04.hex_6b.Thm_Moise_totally_disconnected_homeomorph_extends_plane
-- name    : Moise.totally_disconnected_homeomorph_extends_plane
-- status  : Open
-- author  : @wojtek_politarczyk
-- created : 2026-12-16T22:55:51.893689+00:00
-- url     : https://prove2.me/theorems/046bcef6-569f-5ec5-8385-1eb1024e5b0f
-- title:
--   Extension of homeomorphisms between totally disconnected compact sets in $\mathbb{R}^2$
-- statement:
--   Let $M, M' \subseteq \mathbb{R}^2$ be compact, totally disconnected sets. Every homeomorphism $f : M \to M'$ extends to a self-homeomorphism $F : \mathbb{R}^2 \to \mathbb{R}^2$.
-- source:
--   E. E. Moise, Geometric Topology in Dimensions 2 and 3, Springer GTM 47, 1977, Chapter 13, Theorem 7, pp. 93–96.

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Connected.TotallyDisconnected

namespace Moise

theorem totally_disconnected_homeomorph_extends_plane
    (M M' : Set (EuclideanSpace ℝ (Fin 2)))
    (hM_comp : IsCompact M) (hM'_comp : IsCompact M')
    (hM_disc : IsTotallyDisconnected M) (hM'_disc : IsTotallyDisconnected M')
    (f : M ≃ₜ M') :
    ∃ F : EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2),
      ∀ x : M, F x.1 = (f x).1 := by sorry

end Moise
