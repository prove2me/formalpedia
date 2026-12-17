-- Prove2me | Theorems.hex_35.hex_a9.Thm_Moise_exists_general_position_rotation
-- name    : Moise.exists_general_position_rotation
-- status  : Open
-- author  : @wojtek_politarczyk
-- created : 2026-12-16T23:29:35.236903+00:00
-- url     : https://prove2.me/theorems/35a9e408-a0f2-5206-a3a5-400d3c2c5fd9
-- title:
--   General Position Rotation for Polygonal Links (Ch. 15, p. 101)
-- statement:
--   For every polygonal link $L \subset \mathbb{R}^3$, there exists a linear isometry $R : \mathbb{R}^3 \simeq_{\text{li}} \mathbb{R}^3$ such that $R(L)$ is in general position relative to vertical projection.
-- source:
--   Moise, Geometric Topology in Dimensions 2 and 3 (GTM 47, 1977), Ch. 15, p. 101

import Mathlib.Analysis.InnerProductSpace.PiL2
import Definitions.hex_56.hex_d2.Def_Moise_FundamentalGroupLinks

namespace Moise

theorem exists_general_position_rotation (L : PolygonalLink) :
    ∃ R : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3),
      (L.mapIsometry R).InGeneralPosition := by sorry

end Moise
