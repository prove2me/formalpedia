-- Prove2me | solution 1 for NonPerronKyFan.nonperron_quartic_majorant_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T03:35:26.650592+00:00
-- url     : https://prove2.me/submissions/275f6bde-8a01-47d3-876a-b422ed544047

import Definitions.hex_de.hex_d8.Def_NonPerronKyFanCore_84NSH4

open NonPerronKyFan

theorem solution (u u0 : Int) :
    (u0 * u0 * (1 + 2 * u0)
      + (1 + 2 * u0 + 3 * u0 * u0) * (u * u)
      - (u * u) * (u * u))
    - 2 * u0 * (1 + u0) * (1 + u0) * u
    = (1 - u) * (u - u0) * (u - u0) * (u + 1 + 2 * u0) := by
  have hL :
      (u0 * u0 * (1 + 2 * u0)
        + (1 + 2 * u0 + 3 * u0 * u0) * (u * u)
        - (u * u) * (u * u))
      - 2 * u0 * (1 + u0) * (1 + u0) * u
      = u0 * u0 + 2 * u0 * u0 * u0
        + u * u + 2 * u0 * u * u + 3 * u0 * u0 * u * u
        - u * u * u * u
        - 2 * u0 * u - 4 * u0 * u0 * u - 2 * u0 * u0 * u0 * u := by
    have p1 : u0 * u0 * (1 + 2 * u0) = u0 * u0 + 2 * u0 * u0 * u0 := by
      rw [Int.mul_add, Int.mul_one, ← Int.mul_assoc, Int.mul_comm (u0 * u0) 2, Int.mul_assoc 2 u0 u0]
    have p2 : (1 + 2 * u0 + 3 * u0 * u0) * (u * u)
        = u * u + 2 * u0 * u * u + 3 * u0 * u0 * u * u := by
      rw [Int.add_mul, Int.add_mul, Int.one_mul,
          Int.mul_assoc (2 * u0) u u, Int.mul_assoc (3 * u0 * u0) u u]
    have p3 : (u * u) * (u * u) = u * u * u * u := by
      rw [← Int.mul_assoc (u * u) u u]
    have p4 : 2 * u0 * (1 + u0) * (1 + u0) * u
        = 2 * u0 * u + 4 * u0 * u0 * u + 2 * u0 * u0 * u0 * u := by
      have s1 : (1 + u0) * (1 + u0) = 1 + 2 * u0 + u0 * u0 := by
        rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.one_mul, Int.mul_one]; omega
      rw [Int.mul_assoc (2 * u0) (1 + u0) (1 + u0), s1,
          Int.mul_add, Int.mul_add, Int.mul_one,
          Int.add_mul, Int.add_mul]
      have t1 : 2 * u0 * (2 * u0) = 4 * u0 * u0 := by
        have a : 2 * u0 * (2 * u0) = 2 * (u0 * (2 * u0)) := Int.mul_assoc 2 u0 (2 * u0)
        have b : u0 * (2 * u0) = 2 * u0 * u0 := by
          rw [← Int.mul_assoc, Int.mul_comm u0 2]
        rw [a, b, ← Int.mul_assoc, ← Int.mul_assoc]; rfl
      have t2 : 2 * u0 * (u0 * u0) = 2 * u0 * u0 * u0 := by
        rw [← Int.mul_assoc (2 * u0) u0 u0]
      rw [t1, t2]
    rw [p1, p2, p3, p4]; omega
  have hR :
      (1 - u) * (u - u0) * (u - u0) * (u + 1 + 2 * u0)
      = u0 * u0 + 2 * u0 * u0 * u0
        + u * u + 2 * u0 * u * u + 3 * u0 * u0 * u * u
        - u * u * u * u
        - 2 * u0 * u - 4 * u0 * u0 * u - 2 * u0 * u0 * u0 * u := by
    have q1 : (1 - u) * (u + 1 + 2 * u0) = 1 + 2 * u0 - 2 * u0 * u - u * u := by
      rw [Int.sub_mul, Int.one_mul, Int.mul_add, Int.mul_add, Int.mul_one,
          Int.mul_comm u (2 * u0)]; omega
    have q2 : (u - u0) * (u - u0) = u * u - 2 * u0 * u + u0 * u0 := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm u u0, Int.mul_assoc 2 u0 u]; omega
    have rearr : (1 - u) * (u - u0) * (u - u0) * (u + 1 + 2 * u0)
        = ((1 - u) * (u + 1 + 2 * u0)) * ((u - u0) * (u - u0)) := by
      rw [Int.mul_assoc (1 - u) (u - u0) (u - u0),
          Int.mul_assoc (1 - u) ((u - u0) * (u - u0)) (u + 1 + 2 * u0),
          Int.mul_comm ((u - u0) * (u - u0)) (u + 1 + 2 * u0),
          ← Int.mul_assoc (1 - u) (u + 1 + 2 * u0) ((u - u0) * (u - u0))]
    rw [rearr, q1, q2]
    rw [Int.sub_mul, Int.sub_mul, Int.add_mul,
        Int.one_mul,
        Int.mul_add (2 * u0), Int.mul_sub (2 * u0),
        Int.mul_add (2 * u0 * u), Int.mul_sub (2 * u0 * u),
        Int.mul_add (u * u), Int.mul_sub (u * u)]
    have e1 : 2 * u0 * (u * u) = 2 * u0 * u * u := by rw [← Int.mul_assoc]
    have e2 : 2 * u0 * (2 * u0 * u) = 4 * u0 * u0 * u := by
      rw [← Int.mul_assoc (2 * u0) (2 * u0) u]
      have : 2 * u0 * (2 * u0) = 4 * u0 * u0 := by
        rw [Int.mul_assoc 2 u0 (2 * u0), ← Int.mul_assoc u0 2 u0, Int.mul_comm u0 2,
            ← Int.mul_assoc 2 (2 * u0) u0, ← Int.mul_assoc 2 2 u0]; rfl
      rw [this]
    have e3 : 2 * u0 * (u0 * u0) = 2 * u0 * u0 * u0 := by rw [← Int.mul_assoc]
    have e4 : 2 * u0 * u * (u * u) = 2 * u0 * u * u * u := by rw [← Int.mul_assoc]
    have e5 : 2 * u0 * u * (2 * u0 * u) = 4 * u0 * u0 * u * u := by
      have : 2 * u0 * u * (2 * u0 * u) = (2 * u0 * (2 * u0)) * (u * u) := by
        rw [Int.mul_assoc (2 * u0) u (2 * u0 * u), ← Int.mul_assoc u (2 * u0) u,
            Int.mul_comm u (2 * u0), Int.mul_assoc (2 * u0) u u, ← Int.mul_assoc (2 * u0) (2 * u0) (u * u)]
      have h4 : 2 * u0 * (2 * u0) = 4 * u0 * u0 := by
        rw [Int.mul_assoc 2 u0 (2 * u0), ← Int.mul_assoc u0 2 u0, Int.mul_comm u0 2,
            ← Int.mul_assoc 2 (2 * u0) u0, ← Int.mul_assoc 2 2 u0]; rfl
      rw [this, h4, ← Int.mul_assoc]
    have e6 : 2 * u0 * u * (u0 * u0) = 2 * u0 * u0 * u0 * u := by
      rw [Int.mul_assoc (2 * u0) u (u0 * u0), Int.mul_comm u (u0 * u0),
          ← Int.mul_assoc (2 * u0) (u0 * u0) u, ← Int.mul_assoc (2 * u0) u0 u0]
    have e7 : u * u * (u * u) = u * u * u * u := by rw [← Int.mul_assoc]
    have e8 : u * u * (2 * u0 * u) = 2 * u0 * u * u * u := by
      rw [Int.mul_comm (u * u) (2 * u0 * u), ← Int.mul_assoc]
    have e9 : u * u * (u0 * u0) = u0 * u0 * u * u := by
      rw [Int.mul_comm (u * u) (u0 * u0), ← Int.mul_assoc]
    have c3 : 3 * u0 * u0 * u * u = 3 * (u0 * u0 * u * u) := by
      rw [Int.mul_assoc 3 u0 u0, Int.mul_assoc 3 (u0 * u0) u, Int.mul_assoc 3 (u0 * u0 * u) u]
    have c4 : 4 * u0 * u0 * u * u = 4 * (u0 * u0 * u * u) := by
      rw [Int.mul_assoc 4 u0 u0, Int.mul_assoc 4 (u0 * u0) u, Int.mul_assoc 4 (u0 * u0 * u) u]
    rw [e1, e2, e3, e4, e5, e6, e7, e8, e9, c3, c4]; omega
  rw [hL, hR]
