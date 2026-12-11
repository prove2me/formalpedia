-- Prove2me | solution 1 for MetricGraphVertexZetaSharp.star_laurent_identity_all_d_k
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T10:28:21.70862+00:00
-- url     : https://prove2.me/submissions/8a17f80d-925c-4381-aee7-8538d9ee43c9

import Definitions.hex_bb.hex_0e.Def_MetricGraphVertexZetaSharp_8PK95F

open MetricGraphVertexZetaSharp

theorem solution (d k : Int) :
    d * d * (d * k * (k + 1) * ((3 * d - 2) * k + 2))
      = (d * d * (3 * d - 2) * (k * k) + d * (3 * d * d - 3 * d + 2) * k - (d - 1) * (d - 2))
          * (d * k + 1)
        + (d - 1) * (d - 2) := by
  have lhs_k :
      d * d * (d * k * (k + 1) * ((3 * d - 2) * k + 2))
      = (d * d * d * (3 * d - 2)) * (k * k * k)
        + (3 * d * d * d * d) * (k * k)
        + (2 * d * d * d) * k := by
    have p1 : k * (k + 1) * ((3 * d - 2) * k + 2)
        = (3 * d - 2) * (k * k * k) + (3 * d) * (k * k) + 2 * k := by
      have a : k * (k + 1) = k * k + k := by rw [Int.mul_add, Int.mul_one]
      rw [a, Int.add_mul, Int.mul_add, Int.mul_add]
      have b1 : k * k * ((3 * d - 2) * k) = (3 * d - 2) * (k * k * k) := by
        rw [Int.mul_left_comm (k * k) (3 * d - 2) k, Int.mul_assoc k k k]
      have b2 : k * ((3 * d - 2) * k) = (3 * d - 2) * (k * k) := by
        rw [Int.mul_left_comm k (3 * d - 2) k]
      have b3 : k * k * 2 = 2 * (k * k) := Int.mul_comm (k * k) 2
      have b4 : k * 2 = 2 * k := Int.mul_comm k 2
      have b5 : 2 * (k * k) + (3 * d - 2) * (k * k) = (3 * d) * (k * k) := by
        rw [← Int.add_mul]
        have h : 2 + (3 * d - 2) = 3 * d := by omega
        rw [h]
      omega
    have p2 : d * k * (k + 1) * ((3 * d - 2) * k + 2)
        = d * (k * (k + 1) * ((3 * d - 2) * k + 2)) := by
      simp only [Int.mul_assoc]
    rw [p2, p1]
    rw [Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add]
    have c3 : d * d * (d * ((3 * d - 2) * (k * k * k)))
        = (d * d * d * (3 * d - 2)) * (k * k * k) := by
      simp only [Int.mul_assoc]
    have c2 : d * d * (d * (3 * d * (k * k))) = (3 * d * d * d * d) * (k * k) := by
      calc d * d * (d * (3 * d * (k * k)))
          = d * d * (3 * (d * (d * (k * k)))) := by
            rw [Int.mul_assoc 3 d (k * k), Int.mul_left_comm d 3 (d * (k * k))]
      _ = 3 * (d * d * (d * (d * (k * k)))) := Int.mul_left_comm (d * d) 3 _
      _ = (3 * d * d * d * d) * (k * k) := by simp only [Int.mul_assoc]
    have c1 : d * d * (d * (2 * k)) = (2 * d * d * d) * k := by
      calc d * d * (d * (2 * k)) = d * d * (2 * (d * k)) := by rw [Int.mul_left_comm d 2 k]
      _ = 2 * (d * d * (d * k)) := Int.mul_left_comm (d * d) 2 (d * k)
      _ = (2 * d * d * d) * k := by simp only [Int.mul_assoc]
    omega
  have rhs_k :
      (d * d * (3 * d - 2) * (k * k) + d * (3 * d * d - 3 * d + 2) * k - (d - 1) * (d - 2))
        * (d * k + 1) + (d - 1) * (d - 2)
      = (d * d * d * (3 * d - 2)) * (k * k * k)
        + (d * d * (3 * d * d - 3 * d + 2) + d * d * (3 * d - 2)) * (k * k)
        + (d * (3 * d * d - 3 * d + 2) - d * ((d - 1) * (d - 2))) * k := by
    generalize (d - 1) * (d - 2) = Q
    rw [Int.mul_add, Int.mul_one, Int.sub_mul, Int.add_mul]
    have t3 : d * d * (3 * d - 2) * (k * k) * (d * k)
        = (d * d * d * (3 * d - 2)) * (k * k * k) := by
      calc d * d * (3 * d - 2) * (k * k) * (d * k)
          = d * d * (3 * d - 2) * ((k * k) * (d * k)) := Int.mul_assoc _ _ _
      _ = d * d * (3 * d - 2) * (d * (k * k * k)) := by
          rw [Int.mul_left_comm (k * k) d k, Int.mul_assoc k k k]
      _ = d * d * ((3 * d - 2) * d) * (k * k * k) := by simp only [Int.mul_assoc]
      _ = d * d * (d * (3 * d - 2)) * (k * k * k) := by rw [Int.mul_comm (3 * d - 2) d]
      _ = (d * d * d * (3 * d - 2)) * (k * k * k) := by simp only [Int.mul_assoc]
    have t2 : d * (3 * d * d - 3 * d + 2) * k * (d * k)
        = d * d * (3 * d * d - 3 * d + 2) * (k * k) := by
      calc d * (3 * d * d - 3 * d + 2) * k * (d * k)
          = d * (3 * d * d - 3 * d + 2) * (k * (d * k)) := Int.mul_assoc _ _ _
      _ = d * (3 * d * d - 3 * d + 2) * (d * (k * k)) := by rw [Int.mul_left_comm k d k]
      _ = d * ((3 * d * d - 3 * d + 2) * d) * (k * k) := by simp only [Int.mul_assoc]
      _ = d * (d * (3 * d * d - 3 * d + 2)) * (k * k) := by rw [Int.mul_comm _ d]
      _ = d * d * (3 * d * d - 3 * d + 2) * (k * k) := by simp only [Int.mul_assoc]
    have t1 : Q * (d * k) = d * Q * k := by
      rw [← Int.mul_assoc, Int.mul_comm Q d]
    have c2 : d * d * (3 * d * d - 3 * d + 2) * (k * k) + d * d * (3 * d - 2) * (k * k)
        = (d * d * (3 * d * d - 3 * d + 2) + d * d * (3 * d - 2)) * (k * k) := by
      rw [Int.add_mul]
    have c1 : d * (3 * d * d - 3 * d + 2) * k - d * Q * k
        = (d * (3 * d * d - 3 * d + 2) - d * Q) * k := by
      rw [Int.sub_mul]
    omega
  have eq2 : d * d * (3 * d * d - 3 * d + 2) + d * d * (3 * d - 2) = 3 * d * d * d * d := by
    rw [← Int.mul_add]
    have h : (3 * d * d - 3 * d + 2) + (3 * d - 2) = 3 * d * d := by omega
    rw [h]
    calc d * d * (3 * d * d) = d * d * (3 * (d * d)) := by rw [Int.mul_assoc 3 d d]
    _ = 3 * (d * d * (d * d)) := Int.mul_left_comm (d * d) 3 (d * d)
    _ = 3 * d * d * d * d := by simp only [Int.mul_assoc]
  have eq1 : d * (3 * d * d - 3 * d + 2) - d * ((d - 1) * (d - 2)) = 2 * d * d * d := by
    have hq : (d - 1) * (d - 2) = d * d - 3 * d + 2 := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.one_mul]; omega
    rw [hq, ← Int.mul_sub]
    have h3 : 3 * d * d = 3 * (d * d) := Int.mul_assoc 3 d d
    have h : (3 * d * d - 3 * d + 2) - (d * d - 3 * d + 2) = 2 * (d * d) := by omega
    rw [h, Int.mul_left_comm d 2 (d * d)]
    simp only [Int.mul_assoc]
  rw [lhs_k, rhs_k, eq2, eq1]
