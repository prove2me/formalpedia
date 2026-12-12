-- Prove2me | solution 2 for Airr_9WBRNC.Width3GlobalEightTwentyFifths.thm65_s52_a0_beats_c1_exact_third
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T21:25:18.31963+00:00
-- url     : https://prove2.me/submissions/d2726ab8-26f3-4e0b-bf9d-3d4278eac968

import Definitions.hex_13.hex_25.Def_Width3GlobalEightTwentyFifths_9WBRNC
import Theorems.hex_fb.hex_84.Thm_Airr_9WBRNC_Width3GlobalEightTwentyFifths_quad_concave_pos_0H

open Airr_9WBRNC.Width3GlobalEightTwentyFifths Airr_9WBRNC.Width3GlobalEightTwentyFifths.Q Airr_9WBRNC Width3GlobalEightTwentyFifths Q

theorem solution (D zn yn : Int)
    (hD : 0 < D) (hzn0 : 0 ≤ zn) (hzn_hi : 2 * zn ≤ D)
    (hyn0 : 0 ≤ yn) (hyn_hi : 3 * (D + 2 * zn) * yn ≤ D * (D + zn)) :
    D * D * (D + zn) < 3 * (D - zn - yn) * (D * (D + 2 * zn) + yn * (D + 3 * zn)) := by
  let M : Int := 3 * (D + 2 * zn)
  let Y : Int := M * yn
  let H : Int := D * (D + zn)
  let u : Int := D - 2 * zn
  let p : Int := M * (D - zn)
  let r : Int := M * (D * (D + 2 * zn))
  let q : Int := D + 3 * zn
  let c : Int := M * M * (D * D * (D + zn))
  have hM : 0 < M := by dsimp [M]; omega
  have hH : 0 < H := Int.mul_pos hD (by omega)
  have hu : 0 ≤ u := by dsimp [u]; omega
  have hD_eq : D = u + 2 * zn := by dsimp [u]; omega
  -- Helper quadratic expansion: 3*(p - t)*(r + q*t) - c = (3*p*r - c) + 3*(p*q - r)*t - 3*q*(t*t)
  have hquad : ∀ t : Int,
      3 * (p - t) * (r + q * t) - c = (3 * p * r - c) + 3 * (p * q - r) * t - 3 * q * (t * t) := by
    intro t
    have h1 : (p - t) * (r + q * t) = p * r + (p * q - r) * t - q * (t * t) := by
      rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.sub_mul]
      have c1 : p * (q * t) = p * q * t := (Int.mul_assoc p q t).symm
      have c2 : t * r = r * t := Int.mul_comm t r
      have c3 : t * (q * t) = q * (t * t) := Int.mul_left_comm t q t
      rw [c1, c2, c3]
      omega
    rw [Int.mul_assoc 3 (p - t) (r + q * t), h1, Int.mul_sub, Int.mul_add,
        ← Int.mul_assoc 3 p r, ← Int.mul_assoc 3 (p * q - r) t, ← Int.mul_assoc 3 q (t * t)]
    omega
  -- Positivity of a0 = 3*p*r - c = M^2 * D * (2*u^2 + 10*u*zn + 6*zn^2) > 0
  have hf0 : 0 < 3 * p * r - c := by
    have hfact : 3 * p * r - c = M * M * (D * (3 * (D - zn) * (D + 2 * zn) - D * (D + zn))) := by
      dsimp [p, r, c]
      have hL : 3 * (M * (D - zn)) * (M * (D * (D + 2 * zn)))
              = M * M * (D * (3 * (D - zn) * (D + 2 * zn))) := by
        calc 3 * (M * (D - zn)) * (M * (D * (D + 2 * zn)))
            = (M * (3 * (D - zn))) * (M * (D * (D + 2 * zn))) := by rw [Int.mul_left_comm 3 M]
          _ = M * ((3 * (D - zn)) * (M * (D * (D + 2 * zn)))) := by rw [Int.mul_assoc]
          _ = M * (M * ((3 * (D - zn)) * (D * (D + 2 * zn)))) := by rw [Int.mul_left_comm (3 * (D - zn)) M]
          _ = M * M * (D * (3 * (D - zn) * (D + 2 * zn))) := by
                rw [← Int.mul_assoc, Int.mul_left_comm (3 * (D - zn)) D (D + 2 * zn)]
      have hR : M * M * (D * D * (D + zn)) = M * M * (D * (D * (D + zn))) := by
        rw [Int.mul_assoc D D (D + zn)]
      rw [hL, hR, ← Int.mul_sub, ← Int.mul_sub]
    have hinner : 3 * (D - zn) * (D + 2 * zn) - D * (D + zn) = 2 * (u * u) + 10 * (u * zn) + 6 * (zn * zn) := by
      have h1 : D - zn = u + zn := by omega
      have h2 : D + 2 * zn = u + 4 * zn := by omega
      have h3 : D + zn = u + 3 * zn := by omega
      rw [h1, h2, h3, hD_eq]
      have e1 : 3 * (u + zn) * (u + 4 * zn) = 3 * (u * u) + 15 * (u * zn) + 12 * (zn * zn) := by
        rw [Int.mul_assoc 3 (u + zn) (u + 4 * zn)]
        simp only [Int.add_mul, Int.mul_add]
        have k1 : u * (4 * zn) = 4 * (u * zn) := Int.mul_left_comm u 4 zn
        have k2 : zn * u = u * zn := Int.mul_comm zn u
        have k3 : zn * (4 * zn) = 4 * (zn * zn) := Int.mul_left_comm zn 4 zn
        rw [k1, k2, k3]; omega
      have e2 : (u + 2 * zn) * (u + 3 * zn) = (u * u) + 5 * (u * zn) + 6 * (zn * zn) := by
        rw [Int.add_mul, Int.mul_add, Int.mul_add]
        have k1 : u * (3 * zn) = 3 * (u * zn) := Int.mul_left_comm u 3 zn
        have k2 : 2 * zn * u = 2 * (u * zn) := by rw [Int.mul_assoc, Int.mul_comm zn u]
        have k3 : 2 * zn * (3 * zn) = 6 * (zn * zn) := by
          rw [Int.mul_assoc 2 zn, Int.mul_left_comm zn 3 zn, ← Int.mul_assoc 2 3]; rfl
        rw [k1, k2, k3]; omega
      rw [e1, e2]; omega
    rw [hfact, hinner]
    have hpos : 0 < 2 * (u * u) + 10 * (u * zn) + 6 * (zn * zn) := by
      have huu : 0 ≤ u * u := Int.mul_nonneg hu hu
      have huz : 0 ≤ u * zn := Int.mul_nonneg hu hzn0
      have hzz : 0 ≤ zn * zn := Int.mul_nonneg hzn0 hzn0
      by_cases hzu : zn = 0
      · have : 0 < u * u := Int.mul_pos (by omega) (by omega); omega
      · have : 0 < zn * zn := Int.mul_pos (by omega) (by omega); omega
    exact Int.mul_pos (Int.mul_pos hM hM) (Int.mul_pos hD hpos)
  -- Positivity at upper endpoint H: 3*(p - H)*(r + q*H) - c = 3*D*(5*u^4 + 65*u^3*z + 284*u^2*z^2 + 438*u*z^3 + 90*z^4) > 0
  have hfH : 0 < (3 * p * r - c) + 3 * (p * q - r) * H - 3 * q * (H * H) := by
    rw [← hquad H]
    let u2 := u * u
    let z2 := zn * zn
    let uz := u * zn
    let P1 := 2 * u2 + 10 * uz + 6 * z2
    let P2 := 4 * u2 + 32 * uz + 63 * z2
    have hpH : p - H = P1 := by
      dsimp [p, M, H, P1, u2, z2, uz]
      have h1 : D - zn = u + zn := by omega
      have h2 : D + 2 * zn = u + 4 * zn := by omega
      have h3 : D + zn = u + 3 * zn := by omega
      rw [h1, h2, h3, hD_eq]
      have e1 : 3 * (u + 4 * zn) * (u + zn) = 3 * (u * u) + 15 * (u * zn) + 12 * (zn * zn) := by
        rw [Int.mul_assoc 3 (u + 4 * zn) (u + zn)]
        simp only [Int.add_mul, Int.mul_add]
        have k1 : 4 * zn * u = 4 * (u * zn) := by rw [Int.mul_assoc, Int.mul_comm zn u]
        have k2 : 4 * zn * zn = 4 * (zn * zn) := Int.mul_assoc 4 zn zn
        rw [k1, k2]; omega
      have e2 : (u + 2 * zn) * (u + 3 * zn) = (u * u) + 5 * (u * zn) + 6 * (zn * zn) := by
        rw [Int.add_mul, Int.mul_add, Int.mul_add]
        have k1 : u * (3 * zn) = 3 * (u * zn) := Int.mul_left_comm u 3 zn
        have k2 : 2 * zn * u = 2 * (u * zn) := by rw [Int.mul_assoc, Int.mul_comm zn u]
        have k3 : 2 * zn * (3 * zn) = 6 * (zn * zn) := by
          rw [Int.mul_assoc 2 zn, Int.mul_left_comm zn 3 zn, ← Int.mul_assoc 2 3]; rfl
        rw [k1, k2, k3]; omega
      rw [e1, e2]; omega
    have hrqH : r + q * H = D * P2 := by
      dsimp [r, M, q, H, P2, u2, z2, uz]
      have hpull : 3 * (D + 2 * zn) * (D * (D + 2 * zn)) + (D + 3 * zn) * (D * (D + zn))
                 = D * (3 * ((D + 2 * zn) * (D + 2 * zn)) + (D + 3 * zn) * (D + zn)) := by
        rw [Int.mul_left_comm (3 * (D + 2 * zn)) D (D + 2 * zn),
            Int.mul_left_comm (D + 3 * zn) D (D + zn),
            ← Int.mul_add, Int.mul_assoc 3 (D + 2 * zn) (D + 2 * zn)]
      rw [hpull]
      have h1 : D + 2 * zn = u + 4 * zn := by omega
      have h2 : D + 3 * zn = u + 5 * zn := by omega
      have h3 : D + zn = u + 3 * zn := by omega
      rw [h1, h2, h3]
      have e1 : (u + 4 * zn) * (u + 4 * zn) = u * u + 8 * (u * zn) + 16 * (zn * zn) := by
        rw [Int.add_mul, Int.mul_add, Int.mul_add]
        have k1 : u * (4 * zn) = 4 * (u * zn) := Int.mul_left_comm u 4 zn
        have k2 : 4 * zn * u = 4 * (u * zn) := by rw [Int.mul_assoc, Int.mul_comm zn u]
        have k3 : 4 * zn * (4 * zn) = 16 * (zn * zn) := by
          rw [Int.mul_assoc 4 zn, Int.mul_left_comm zn 4 zn, ← Int.mul_assoc 4 4]; rfl
        rw [k1, k2, k3]; omega
      have e2 : (u + 5 * zn) * (u + 3 * zn) = u * u + 8 * (u * zn) + 15 * (zn * zn) := by
        rw [Int.add_mul, Int.mul_add, Int.mul_add]
        have k1 : u * (3 * zn) = 3 * (u * zn) := Int.mul_left_comm u 3 zn
        have k2 : 5 * zn * u = 5 * (u * zn) := by rw [Int.mul_assoc, Int.mul_comm zn u]
        have k3 : 5 * zn * (3 * zn) = 15 * (zn * zn) := by
          rw [Int.mul_assoc 5 zn, Int.mul_left_comm zn 3 zn, ← Int.mul_assoc 5 3]; rfl
        rw [k1, k2, k3]; omega
      rw [e1, e2]; exact congrArg (D * ·) (by omega)
    have hP1P2 : P1 * P2 = 8 * (u2 * u2) + 104 * (u2 * uz) + 470 * (u2 * z2) + 822 * (uz * z2) + 378 * (z2 * z2) := by
      dsimp [P1, P2]
      have huz2 : uz * uz = u2 * z2 := by
        dsimp [uz, u2, z2]
        rw [Int.mul_assoc u zn, Int.mul_left_comm zn u zn, ← Int.mul_assoc u u]
      rw [Int.add_mul, Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add]
      have s1 : (2 * u2) * (4 * u2) = 8 * (u2 * u2) := by rw [Int.mul_assoc 2 u2, Int.mul_left_comm u2 4 u2, ← Int.mul_assoc 2 4]; rfl
      have s2 : (2 * u2) * (32 * uz) = 64 * (u2 * uz) := by rw [Int.mul_assoc 2 u2, Int.mul_left_comm u2 32 uz, ← Int.mul_assoc 2 32]; rfl
      have s3 : (2 * u2) * (63 * z2) = 126 * (u2 * z2) := by rw [Int.mul_assoc 2 u2, Int.mul_left_comm u2 63 z2, ← Int.mul_assoc 2 63]; rfl
      have s4 : (10 * uz) * (4 * u2) = 40 * (u2 * uz) := by rw [Int.mul_assoc 10 uz, Int.mul_left_comm uz 4 u2, ← Int.mul_assoc 10 4, Int.mul_comm uz u2]; rfl
      have s5 : (10 * uz) * (32 * uz) = 320 * (u2 * z2) := by rw [Int.mul_assoc 10 uz, Int.mul_left_comm uz 32 uz, ← Int.mul_assoc 10 32, huz2]; rfl
      have s6 : (10 * uz) * (63 * z2) = 630 * (uz * z2) := by rw [Int.mul_assoc 10 uz, Int.mul_left_comm uz 63 z2, ← Int.mul_assoc 10 63]; rfl
      have s7 : (6 * z2) * (4 * u2) = 24 * (u2 * z2) := by rw [Int.mul_assoc 6 z2, Int.mul_left_comm z2 4 u2, ← Int.mul_assoc 6 4, Int.mul_comm z2 u2]; rfl
      have s8 : (6 * z2) * (32 * uz) = 192 * (uz * z2) := by rw [Int.mul_assoc 6 z2, Int.mul_left_comm z2 32 uz, ← Int.mul_assoc 6 32, Int.mul_comm z2 uz]; rfl
      have s9 : (6 * z2) * (63 * z2) = 378 * (z2 * z2) := by rw [Int.mul_assoc 6 z2, Int.mul_left_comm z2 63 z2, ← Int.mul_assoc 6 63]; rfl
      rw [s1, s2, s3, s4, s5, s6, s7, s8, s9]; omega
    have hSub : 3 * (D * ((D + 2 * zn) * (D + 2 * zn) * (D + zn)))
              = 3 * (u2 * u2) + 39 * (u2 * uz) + 186 * (u2 * z2) + 384 * (uz * z2) + 288 * (z2 * z2) := by
      have h1 : D + 2 * zn = u + 4 * zn := by omega
      have h2 : D + zn = u + 3 * zn := by omega
      have hA : (D + 2 * zn) * (D + 2 * zn) = u2 + 8 * uz + 16 * z2 := by
        rw [h1]; dsimp [u2, z2, uz]
        rw [Int.add_mul, Int.mul_add, Int.mul_add]
        have k1 : u * (4 * zn) = 4 * (u * zn) := Int.mul_left_comm u 4 zn
        have k2 : 4 * zn * u = 4 * (u * zn) := by rw [Int.mul_assoc, Int.mul_comm zn u]
        have k3 : 4 * zn * (4 * zn) = 16 * (zn * zn) := by
          rw [Int.mul_assoc 4 zn, Int.mul_left_comm zn 4 zn, ← Int.mul_assoc 4 4]; rfl
        rw [k1, k2, k3]; omega
      have hB : D * (D + zn) = u2 + 5 * uz + 6 * z2 := by
        rw [h2, hD_eq]; dsimp [u2, z2, uz]
        rw [Int.add_mul, Int.mul_add, Int.mul_add]
        have k1 : u * (3 * zn) = 3 * (u * zn) := Int.mul_left_comm u 3 zn
        have k2 : 2 * zn * u = 2 * (u * zn) := by rw [Int.mul_assoc, Int.mul_comm zn u]
        have k3 : 2 * zn * (3 * zn) = 6 * (zn * zn) := by
          rw [Int.mul_assoc 2 zn, Int.mul_left_comm zn 3 zn, ← Int.mul_assoc 2 3]; rfl
        rw [k1, k2, k3]; omega
      have hre : D * ((D + 2 * zn) * (D + 2 * zn) * (D + zn)) = (D * (D + zn)) * ((D + 2 * zn) * (D + 2 * zn)) := by
        rw [Int.mul_comm ((D + 2 * zn) * (D + 2 * zn)) (D + zn), ← Int.mul_assoc]
      rw [hre, hA, hB]
      have huz2 : uz * uz = u2 * z2 := by
        dsimp [uz, u2, z2]
        rw [Int.mul_assoc u zn, Int.mul_left_comm zn u zn, ← Int.mul_assoc u u]
      have hprod : (u2 + 5 * uz + 6 * z2) * (u2 + 8 * uz + 16 * z2)
                 = (u2 * u2) + 13 * (u2 * uz) + 62 * (u2 * z2) + 128 * (uz * z2) + 96 * (z2 * z2) := by
        rw [Int.add_mul, Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add]
        have s1 : u2 * (8 * uz) = 8 * (u2 * uz) := Int.mul_left_comm u2 8 uz
        have s2 : u2 * (16 * z2) = 16 * (u2 * z2) := Int.mul_left_comm u2 16 z2
        have s3 : (5 * uz) * u2 = 5 * (u2 * uz) := by rw [Int.mul_assoc, Int.mul_comm uz u2]
        have s4 : (5 * uz) * (8 * uz) = 40 * (u2 * z2) := by rw [Int.mul_assoc 5 uz, Int.mul_left_comm uz 8 uz, ← Int.mul_assoc 5 8, huz2]; rfl
        have s5 : (5 * uz) * (16 * z2) = 80 * (uz * z2) := by rw [Int.mul_assoc 5 uz, Int.mul_left_comm uz 16 z2, ← Int.mul_assoc 5 16]; rfl
        have s6 : (6 * z2) * u2 = 6 * (u2 * z2) := by rw [Int.mul_assoc, Int.mul_comm z2 u2]
        have s7 : (6 * z2) * (8 * uz) = 48 * (uz * z2) := by rw [Int.mul_assoc 6 z2, Int.mul_left_comm z2 8 uz, ← Int.mul_assoc 6 8, Int.mul_comm z2 uz]; rfl
        have s8 : (6 * z2) * (16 * z2) = 96 * (z2 * z2) := by rw [Int.mul_assoc 6 z2, Int.mul_left_comm z2 16 z2, ← Int.mul_assoc 6 16]; rfl
        rw [s1, s2, s3, s4, s5, s6, s7, s8]; omega
      rw [hprod]; omega
    have hfull : 3 * (p - H) * (r + q * H) - c
               = 3 * D * (P1 * P2 - 3 * (D * ((D + 2 * zn) * (D + 2 * zn) * (D + zn)))) := by
      rw [hpH, hrqH]
      have hL : 3 * P1 * (D * P2) = 3 * D * (P1 * P2) := by
        rw [Int.mul_assoc 3 P1, Int.mul_left_comm P1 D P2, ← Int.mul_assoc 3 D]
      have hR : c = 3 * D * (3 * (D * ((D + 2 * zn) * (D + 2 * zn) * (D + zn)))) := by
        dsimp [c, M]
        calc 3 * (D + 2 * zn) * (3 * (D + 2 * zn)) * (D * D * (D + zn))
            = (3 * (3 * ((D + 2 * zn) * (D + 2 * zn)))) * (D * (D * (D + zn))) := by
                rw [Int.mul_assoc 3 (D + 2 * zn), Int.mul_left_comm (D + 2 * zn) 3, Int.mul_assoc D D (D + zn)]
          _ = 3 * (D * (3 * (D * ((D + 2 * zn) * (D + 2 * zn) * (D + zn))))) := by
                rw [Int.mul_assoc 3, Int.mul_left_comm (3 * ((D + 2 * zn) * (D + 2 * zn))) D,
                    Int.mul_assoc 3, Int.mul_left_comm ((D + 2 * zn) * (D + 2 * zn)) D]
          _ = 3 * D * (3 * (D * ((D + 2 * zn) * (D + 2 * zn) * (D + zn)))) := by rw [← Int.mul_assoc]
      rw [hL, hR, ← Int.mul_sub]
    rw [hfull, hP1P2, hSub]
    have hu2 : 0 ≤ u2 := Int.mul_nonneg hu hu
    have hz2 : 0 ≤ z2 := Int.mul_nonneg hzn0 hzn0
    have huz : 0 ≤ uz := Int.mul_nonneg hu hzn0
    have h1 : 0 ≤ u2 * u2 := Int.mul_nonneg hu2 hu2
    have h2 : 0 ≤ u2 * uz := Int.mul_nonneg hu2 huz
    have h3 : 0 ≤ u2 * z2 := Int.mul_nonneg hu2 hz2
    have h4 : 0 ≤ uz * z2 := Int.mul_nonneg huz hz2
    have h5 : 0 ≤ z2 * z2 := Int.mul_nonneg hz2 hz2
    have hdiff_pos : 0 < (8 * (u2 * u2) + 104 * (u2 * uz) + 470 * (u2 * z2) + 822 * (uz * z2) + 378 * (z2 * z2))
                       - (3 * (u2 * u2) + 39 * (u2 * uz) + 186 * (u2 * z2) + 384 * (uz * z2) + 288 * (z2 * z2)) := by
      by_cases hzu : zn = 0
      · have : 0 < u2 * u2 := Int.mul_pos (Int.mul_pos (by omega) (by omega)) (Int.mul_pos (by omega) (by omega)); omega
      · have : 0 < z2 * z2 := Int.mul_pos (Int.mul_pos (by omega) (by omega)) (Int.mul_pos (by omega) (by omega)); omega
    exact Int.mul_pos (by omega) hdiff_pos
  have hQY_pos : 0 < 3 * (p - Y) * (r + q * Y) - c := by
    rw [hquad Y]
    exact quad_concave_pos_0H (3 * p * r - c) (3 * (p * q - r)) (3 * q) H Y hH (by dsimp [q]; omega)
      (Int.mul_nonneg (by omega) hyn0) hyn_hi hf0 hfH
  have hQY_eq : 3 * (p - Y) * (r + q * Y) - c
              = M * M * (3 * (D - zn - yn) * (D * (D + 2 * zn) + yn * (D + 3 * zn)) - D * D * (D + zn)) := by
    dsimp [p, r, q, c, Y]
    have h1 : M * (D - zn) - M * yn = M * (D - zn - yn) := by rw [← Int.mul_sub]
    have h2 : M * (D * (D + 2 * zn)) + (D + 3 * zn) * (M * yn) = M * (D * (D + 2 * zn) + yn * (D + 3 * zn)) := by
      rw [Int.mul_left_comm (D + 3 * zn) M yn, Int.mul_comm (D + 3 * zn) yn, ← Int.mul_add]
    rw [h1, h2]
    have h3 : 3 * (M * (D - zn - yn)) * (M * (D * (D + 2 * zn) + yn * (D + 3 * zn)))
            = M * M * (3 * (D - zn - yn) * (D * (D + 2 * zn) + yn * (D + 3 * zn))) := by
      calc 3 * (M * (D - zn - yn)) * (M * (D * (D + 2 * zn) + yn * (D + 3 * zn)))
          = (M * (3 * (D - zn - yn))) * (M * (D * (D + 2 * zn) + yn * (D + 3 * zn))) := by
              rw [Int.mul_left_comm 3 M]
        _ = M * ((3 * (D - zn - yn)) * (M * (D * (D + 2 * zn) + yn * (D + 3 * zn)))) := by rw [Int.mul_assoc]
        _ = M * (M * ((3 * (D - zn - yn)) * (D * (D + 2 * zn) + yn * (D + 3 * zn)))) := by
              rw [Int.mul_left_comm (3 * (D - zn - yn)) M]
        _ = M * M * (3 * (D - zn - yn) * (D * (D + 2 * zn) + yn * (D + 3 * zn))) := by rw [← Int.mul_assoc]
    rw [h3, ← Int.mul_sub]
  rw [hQY_eq] at hQY_pos
  have hMM : 0 < M * M := Int.mul_pos hM hM
  by_cases hle : 3 * (D - zn - yn) * (D * (D + 2 * zn) + yn * (D + 3 * zn)) - D * D * (D + zn) ≤ 0
  · have : M * M * (3 * (D - zn - yn) * (D * (D + 2 * zn) + yn * (D + 3 * zn)) - D * D * (D + zn)) ≤ 0 :=
      Int.mul_nonpos_of_nonneg_of_nonpos (by omega) hle
    omega
  · omega
