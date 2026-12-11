-- Prove2me | solution 1 for ReinhartNDL.stability_imbalance_am_gm_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T00:41:49.130484+00:00
-- url     : https://prove2.me/submissions/82db9f42-fc20-4862-a175-26db073bff34

import Definitions.hex_34.hex_95.Def_ReinhartNormalizedDistanceLaplacianCore_8JDTRK
import Theorems.hex_1a.hex_e6.Thm_ReinhartNDL_mul_interchange
import Theorems.hex_37.hex_e1.Thm_ReinhartNDL_mul_sq
import Theorems.hex_7f.hex_fa.Thm_ReinhartNDL_sq_add
import Theorems.hex_13.hex_e6.Thm_ReinhartNDL_sq_sub

open ReinhartNDL

theorem solution (n p q L : Int) :
    3 * n * ((3 * n * (p * p + q * q) + 2 * p * q * (L * L))
              * (3 * n * (p * p + q * q) + 2 * p * q * (L * L)))
      - 16 * ((3 * n * p * q * L) * (3 * n * p * q * L))
      = 3 * n * ((3 * n * (p * p + q * q) - 2 * p * q * (L * L))
                  * (3 * n * (p * p + q * q) - 2 * p * q * (L * L)))
        + 72 * (n * n) * (p * q) * (L * L) * ((p - q) * (p - q)) := by
  let U : Int := 3 * n * (p * p + q * q)
  let V : Int := 2 * p * q * (L * L)
  have hdiff : (U + V) * (U + V) - (U - V) * (U - V) = 4 * (U * V) := by
    rw [sq_add U V, sq_sub U V]; omega
  have h1 : 3 * n * ((U + V) * (U + V)) - 3 * n * ((U - V) * (U - V))
      = 3 * n * (4 * (U * V)) := by
    rw [← Int.mul_sub (3 * n), hdiff]
  have hUV : 3 * n * (4 * (U * V))
      = 72 * (n * n) * (p * q) * (L * L) * (p * p + q * q) := by
    dsimp only [U, V]
    have hV : 2 * p * q * (L * L) = 2 * ((p * q) * (L * L)) := by
      rw [Int.mul_assoc 2 p q, Int.mul_assoc 2 (p * q) (L * L)]
    rw [hV]
    have ha : (3 * n * (p * p + q * q)) * (2 * ((p * q) * (L * L)))
        = 6 * (n * ((p * q) * (L * L)) * (p * p + q * q)) := by
      rw [mul_interchange (3 * n) (p * p + q * q) 2 ((p * q) * (L * L))]
      have h32 : 3 * n * 2 = 6 * n := by omega
      rw [h32, Int.mul_assoc 6 n, Int.mul_comm (p * p + q * q) ((p * q) * (L * L)),
          ← Int.mul_assoc n ((p * q) * (L * L)) (p * p + q * q)]
    rw [ha]
    have hb : 3 * n * (4 * (6 * (n * ((p * q) * (L * L)) * (p * p + q * q))))
        = 72 * ((n * n) * ((p * q) * (L * L)) * (p * p + q * q)) := by
      rw [← Int.mul_assoc 4 6, Int.mul_assoc 3 n, ← Int.mul_assoc n (4 * 6),
          Int.mul_comm n (4 * 6), Int.mul_assoc (4 * 6) n, ← Int.mul_assoc 3 (4 * 6)]
      have h72 : (3 : Int) * (4 * 6) = 72 := rfl
      rw [h72]
      apply congrArg (72 * ·)
      rw [← Int.mul_assoc n (n * ((p * q) * (L * L))) (p * p + q * q),
          ← Int.mul_assoc n n ((p * q) * (L * L))]
    rw [hb]
    rw [Int.mul_assoc 72 (n * n) (p * q), Int.mul_assoc 72 ((n * n) * (p * q)) (L * L),
        Int.mul_assoc 72 (((n * n) * (p * q)) * (L * L)) (p * p + q * q),
        Int.mul_assoc (n * n) (p * q) (L * L)]
  have h16 : 16 * ((3 * n * p * q * L) * (3 * n * p * q * L))
      = 72 * (n * n) * (p * q) * (L * L) * (2 * (p * q)) := by
    have ha : 3 * n * p * q * L = (3 * n) * ((p * q) * L) := by
      rw [Int.mul_assoc (3 * n) p q, Int.mul_assoc (3 * n) (p * q) L]
    rw [ha, mul_sq (3 * n) ((p * q) * L), mul_sq 3 n, mul_sq (p * q) L]
    have hb : 16 * ((3 * 3 * (n * n)) * ((p * q) * (p * q) * (L * L)))
        = 144 * ((n * n) * ((p * q) * (L * L)) * (p * q)) := by
      rw [← Int.mul_assoc 16 (3 * 3 * (n * n)), ← Int.mul_assoc 16 (3 * 3) (n * n)]
      have h144 : (16 : Int) * (3 * 3) = 144 := rfl
      rw [h144, Int.mul_assoc 144 (n * n)]
      apply congrArg (144 * ·)
      rw [Int.mul_assoc (n * n) ((p * q) * (L * L)) (p * q)]
      apply congrArg ((n * n) * ·)
      rw [Int.mul_assoc (p * q) (p * q) (L * L), Int.mul_comm (p * q) (L * L),
          ← Int.mul_assoc (p * q) (L * L) (p * q)]
      have hcomm : (p * q) * (L * L) = (L * L) * (p * q) := Int.mul_comm (p * q) (L * L)
      rw [hcomm]
    rw [hb]
    have hc : 72 * (n * n) * (p * q) * (L * L) * (2 * (p * q))
        = 144 * ((n * n) * ((p * q) * (L * L)) * (p * q)) := by
      rw [Int.mul_assoc (72 * (n * n)) (p * q) (L * L),
          Int.mul_assoc 72 (n * n) ((p * q) * (L * L)),
          Int.mul_assoc 72 ((n * n) * ((p * q) * (L * L))) (2 * (p * q)),
          ← Int.mul_assoc ((n * n) * ((p * q) * (L * L))) 2 (p * q),
          Int.mul_comm ((n * n) * ((p * q) * (L * L))) 2,
          Int.mul_assoc 2 ((n * n) * ((p * q) * (L * L))) (p * q),
          ← Int.mul_assoc 72 2]
      have : (72 : Int) * 2 = 144 := rfl
      rw [this]
    rw [hc]
  have hFinal : 72 * (n * n) * (p * q) * (L * L) * (p * p + q * q)
        - 72 * (n * n) * (p * q) * (L * L) * (2 * (p * q))
      = 72 * (n * n) * (p * q) * (L * L) * ((p - q) * (p - q)) := by
    rw [← Int.mul_sub, sq_sub p q]
    apply congrArg ((72 * (n * n) * (p * q) * (L * L)) * ·)
    omega
  change 3 * n * ((U + V) * (U + V)) - 16 * ((3 * n * p * q * L) * (3 * n * p * q * L))
      = 3 * n * ((U - V) * (U - V)) + 72 * (n * n) * (p * q) * (L * L) * ((p - q) * (p - q))
  omega
