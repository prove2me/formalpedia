-- Prove2me | solution 1 for MetricGraphVertexZetaSharp.catalan_denominator_factorization
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T10:22:10.573796+00:00
-- url     : https://prove2.me/submissions/73f183c8-9989-4b61-987e-981c19ec177f

import Mathlib
import Definitions.hex_bb.hex_0e.Def_MetricGraphVertexZetaSharp_8PK95F

open MetricGraphVertexZetaSharp
theorem solution (d t : Int) :
    (d - 1) - d * d * (t * (1 - t)) = (d * t - 1) * (d * t - (d - 1)) := by ring
