-- Prove2me | solution 2 for MetricGraphVertexZetaSharp.catalan_denominator_factorization
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T10:24:29.017634+00:00
-- url     : https://prove2.me/submissions/4c9a7e6b-44bc-4874-aec0-ebd796112c36

import Definitions.hex_bb.hex_0e.Def_MetricGraphVertexZetaSharp_8PK95F

open MetricGraphVertexZetaSharp

theorem solution (d t : Int) :
    (d - 1) - d * d * (t * (1 - t)) = (d * t - 1) * (d * t - (d - 1)) := by
  have h1 : (d * t - 1) * (d * t - (d - 1))
      = d * t * (d * t) - d * t * (d - 1) - (d * t - (d - 1)) := by
    rw [Int.sub_mul, Int.mul_sub, Int.one_mul]
  have h2 : d * t * (d * t) = d * d * (t * t) := by
    calc d * t * (d * t) = d * (t * (d * t)) := Int.mul_assoc _ _ _
    _ = d * (d * (t * t)) := by rw [Int.mul_left_comm t d t]
    _ = d * d * (t * t) := by rw [← Int.mul_assoc]
  have h3 : d * t * (d - 1) = d * d * t - d * t := by
    rw [Int.mul_sub, Int.mul_one, Int.mul_comm (d * t) d, ← Int.mul_assoc]
  have h4 : d * d * (t * (1 - t)) = d * d * t - d * d * (t * t) := by
    rw [Int.mul_sub, Int.mul_one, Int.mul_sub]
  omega
