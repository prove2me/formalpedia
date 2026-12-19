-- Prove2me | Theorems.hex_41.hex_06.Thm_Moise_exists_general_position_rotation_v2
-- name    : Moise.exists_general_position_rotation_v2
-- status  : Open
-- author  : @wojtek_politarczyk
-- created : 2026-12-18T13:45:23.00718+00:00
-- url     : https://prove2.me/theorems/41063a32-921a-593a-839e-6620b0dc855f
-- title:
--   General Position Rotation for Polygonal Links (Ch. 15, p. 101)
-- statement:
--   For every polygonal link $L \subset \mathbb{R}^3$, there exists a linear isometry $R : \mathbb{R}^3 \simeq_{\text{li}} \mathbb{R}^3$ such that $R(L)$ is in general position relative to vertical projection.
-- source:
--   Moise, Geometric Topology in Dimensions 2 and 3 (GTM 47, 1977), Ch. 15, p. 101

import Mathlib.Analysis.InnerProductSpace.PiL2
import Definitions.hex_32.hex_06.Def_Moise_FundamentalGroupLinks_v2

namespace Moise

theorem exists_general_position_rotation_v2 (L : PolygonalLink) :
    ∃ R : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3),
      (L.mapIsometry R).InGeneralPosition := by sorry

end Moise
