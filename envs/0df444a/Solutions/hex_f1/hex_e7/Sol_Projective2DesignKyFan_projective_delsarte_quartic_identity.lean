-- Prove2me | solution 1 for Projective2DesignKyFan.projective_delsarte_quartic_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T16:29:11.402592+00:00
-- url     : https://prove2.me/submissions/01b4ac18-fa85-4c5c-b9e3-4232debe0149

import Definitions.hex_8c.hex_4e.Def_Projective2DesignKyFanCore_96ZRHP

open Projective2DesignKyFan

theorem solution (u u0 : Int) :
    (u0 * u0 * (1 + 2 * u0)
      + (1 + 2 * u0 + 3 * u0 * u0) * (u * u)
      - u * u * u * u)
      - (2 * u0 * (1 + u0) * (1 + u0)) * u
    = (1 - u) * (u - u0) * (u - u0) * (u + 1 + 2 * u0) := by
  have h1 : (u - u0) * (u - u0) = u * u - 2 * (u0 * u) + u0 * u0 := by
    have a := Int.mul_sub (u - u0) u u0
    have b := Int.sub_mul u u0 u
    have c := Int.sub_mul u u0 u0
    have d : u * u0 = u0 * u := Int.mul_comm u u0
    omega
  have h2 : (1 - u) * (u - u0) * (u - u0)
      = u * u - 2 * (u0 * u) + u0 * u0
        - u * u * u + 2 * (u0 * (u * u)) - u0 * u0 * u := by
    rw [Int.mul_assoc (1 - u) (u - u0) (u - u0), h1]
    have p1 := Int.sub_mul 1 u (u * u - 2 * (u0 * u) + u0 * u0)
    have p2 := Int.mul_add u (u * u - 2 * (u0 * u)) (u0 * u0)
    have p3 := Int.mul_sub u (u * u) (2 * (u0 * u))
    have p4 : u * (2 * (u0 * u)) = 2 * (u0 * (u * u)) := by
      rw [← Int.mul_assoc, Int.mul_comm u 2, Int.mul_assoc 2 u (u0 * u),
          Int.mul_left_comm u u0 u]
    have p5 : u * (u0 * u0) = u0 * u0 * u := Int.mul_comm u (u0 * u0)
    have p6 : u * (u * u) = u * u * u := (Int.mul_assoc u u u).symm
    omega
  rw [h2]
  let A := u * u - 2 * (u0 * u) + u0 * u0 - u * u * u + 2 * (u0 * (u * u)) - u0 * u0 * u
  have erhs : A * (u + 1 + 2 * u0) = A * u + A + A * (2 * u0) := by
    rw [Int.mul_add, Int.mul_add, Int.mul_one]
  rw [erhs]
  have eAu :
      A * u = u * u * u - 2 * (u0 * (u * u)) + u0 * u0 * u
              - u * u * u * u + 2 * (u0 * (u * u * u)) - u0 * u0 * (u * u) := by
    dsimp [A]
    have q1 := Int.sub_mul (u * u - 2 * (u0 * u) + u0 * u0 - u * u * u + 2 * (u0 * (u * u))) (u0 * u0 * u) u
    have q2 := Int.add_mul (u * u - 2 * (u0 * u) + u0 * u0 - u * u * u) (2 * (u0 * (u * u))) u
    have q3 := Int.sub_mul (u * u - 2 * (u0 * u) + u0 * u0) (u * u * u) u
    have q4 := Int.add_mul (u * u - 2 * (u0 * u)) (u0 * u0) u
    have q5 := Int.sub_mul (u * u) (2 * (u0 * u)) u
    have r1 : 2 * (u0 * u) * u = 2 * (u0 * (u * u)) := by
      rw [Int.mul_assoc 2 (u0 * u) u, Int.mul_assoc u0 u u]
    have r2 : 2 * (u0 * (u * u)) * u = 2 * (u0 * (u * u * u)) := by
      rw [Int.mul_assoc 2 (u0 * (u * u)) u, Int.mul_assoc u0 (u * u) u]
    have r3 : u0 * u0 * u * u = u0 * u0 * (u * u) := Int.mul_assoc (u0 * u0) u u
    omega
  have eA2 :
      A * (2 * u0) = 2 * (u0 * (u * u)) - 4 * (u0 * u0 * u) + 2 * (u0 * u0 * u0)
                     - 2 * (u0 * (u * u * u)) + 4 * (u0 * u0 * (u * u)) - 2 * (u0 * u0 * u0 * u) := by
    dsimp [A]
    have q1 := Int.sub_mul (u * u - 2 * (u0 * u) + u0 * u0 - u * u * u + 2 * (u0 * (u * u))) (u0 * u0 * u) (2 * u0)
    have q2 := Int.add_mul (u * u - 2 * (u0 * u) + u0 * u0 - u * u * u) (2 * (u0 * (u * u))) (2 * u0)
    have q3 := Int.sub_mul (u * u - 2 * (u0 * u) + u0 * u0) (u * u * u) (2 * u0)
    have q4 := Int.add_mul (u * u - 2 * (u0 * u)) (u0 * u0) (2 * u0)
    have q5 := Int.sub_mul (u * u) (2 * (u0 * u)) (2 * u0)
    have s1 : u * u * (2 * u0) = 2 * (u0 * (u * u)) := by
      rw [Int.mul_comm (u * u) (2 * u0), Int.mul_assoc 2 u0 (u * u)]
    have s2 : 2 * (u0 * u) * (2 * u0) = 4 * (u0 * u0 * u) := by
      have t1 : (u0 * u) * u0 = u0 * u0 * u := by rw [Int.mul_right_comm]
      have t2 : 2 * (u0 * u) * (2 * u0) = 2 * 2 * ((u0 * u) * u0) := by
        rw [Int.mul_assoc 2 (u0 * u) (2 * u0), Int.mul_left_comm (u0 * u) 2 u0,
            ← Int.mul_assoc 2 2 ((u0 * u) * u0)]
      rw [t2, t1]; omega
    have s3 : u0 * u0 * (2 * u0) = 2 * (u0 * u0 * u0) := by
      rw [Int.mul_comm (u0 * u0) (2 * u0), Int.mul_assoc 2 u0 (u0 * u0), ← Int.mul_assoc u0 u0 u0]
    have s4 : u * u * u * (2 * u0) = 2 * (u0 * (u * u * u)) := by
      rw [Int.mul_comm (u * u * u) (2 * u0), Int.mul_assoc 2 u0 (u * u * u)]
    have s5 : 2 * (u0 * (u * u)) * (2 * u0) = 4 * (u0 * u0 * (u * u)) := by
      have t1 : (u0 * (u * u)) * u0 = u0 * u0 * (u * u) := by rw [Int.mul_right_comm]
      have t2 : 2 * (u0 * (u * u)) * (2 * u0) = 2 * 2 * ((u0 * (u * u)) * u0) := by
        rw [Int.mul_assoc 2 (u0 * (u * u)) (2 * u0), Int.mul_left_comm (u0 * (u * u)) 2 u0,
            ← Int.mul_assoc 2 2 ((u0 * (u * u)) * u0)]
      rw [t2, t1]; omega
    have s6 : u0 * u0 * u * (2 * u0) = 2 * (u0 * u0 * u0 * u) := by
      rw [Int.mul_right_comm (u0 * u0) u (2 * u0), s3, Int.mul_assoc 2 (u0 * u0 * u0) u]
    omega
  have l1 : u0 * u0 * (1 + 2 * u0) = u0 * u0 + 2 * (u0 * u0 * u0) := by
    rw [Int.mul_add, Int.mul_one]
    have t : u0 * u0 * (2 * u0) = 2 * (u0 * u0 * u0) := by
      rw [Int.mul_comm (u0 * u0) (2 * u0), Int.mul_assoc 2 u0 (u0 * u0), ← Int.mul_assoc u0 u0 u0]
    exact congrArg (u0 * u0 + ·) t
  have l2 : (1 + 2 * u0 + 3 * u0 * u0) * (u * u)
      = u * u + 2 * (u0 * (u * u)) + 3 * (u0 * u0 * (u * u)) := by
    rw [Int.add_mul, Int.add_mul, Int.one_mul, Int.mul_assoc 2 u0 (u * u),
        Int.mul_assoc 3 u0 u0, Int.mul_assoc 3 (u0 * u0) (u * u)]
  have l3 : 2 * u0 * (1 + u0) * (1 + u0) * u
      = 2 * (u0 * u) + 4 * (u0 * u0 * u) + 2 * (u0 * u0 * u0 * u) := by
    have p1 : (1 + u0) * (1 + u0) = 1 + 2 * u0 + u0 * u0 := by
      have a := Int.add_mul 1 u0 (1 + u0)
      have b := Int.mul_add u0 1 u0
      omega
    rw [Int.mul_assoc (2 * u0) (1 + u0) (1 + u0), p1, Int.mul_add, Int.mul_add, Int.mul_one]
    have q1 : 2 * u0 * (2 * u0) = 4 * (u0 * u0) := by
      rw [Int.mul_assoc 2 u0 (2 * u0), Int.mul_left_comm u0 2 u0, ← Int.mul_assoc 2 2 (u0 * u0)]
      omega
    have q2 : 2 * u0 * (u0 * u0) = 2 * (u0 * u0 * u0) := by
      rw [Int.mul_assoc 2 u0 (u0 * u0), ← Int.mul_assoc u0 u0 u0]
    rw [q1, q2, Int.add_mul, Int.add_mul, Int.mul_assoc 2 u0 u,
        Int.mul_assoc 4 (u0 * u0) u, Int.mul_assoc 2 (u0 * u0 * u0) u]
  rw [eAu, eA2, l1, l2, l3]
  dsimp [A]
  omega
