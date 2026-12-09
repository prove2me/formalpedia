-- Prove2me | solution 2 for DistanceThreeEigSwitching.thm1_lattice_two_param_det_and_trace
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T16:23:09.66835+00:00
-- url     : https://prove2.me/submissions/97164013-299c-42cc-9ab0-65ef9fdba891

import Definitions.hex_76.hex_0b.Def_DistanceThreeEigSwitchingCore_87HTDY

open DistanceThreeEigSwitching

theorem solution (t p : Int) :
    let h11 : Int := p * (2 * t - 1) - t
    let h22 : Int := (t - p) * (2 * t - 1) - t
    let q : Int := p * (t - p)
    let cNum : Int := 3 * (t - 2) * q - 4 * t * (t - 1)
    let cDen : Int := 3 * (t - 2) * q
    (h11 + h22 = t * (2 * t - 3)) ∧
    (4 * h11 * h22 * cDen -
      q * ((9 * t * t + (t - 2) * (t - 2)) * cDen + 6 * t * (t - 2) * cNum) = 0) := by
  dsimp only
  constructor
  · have h1 : p * (2 * t - 1) + (t - p) * (2 * t - 1) = (p + (t - p)) * (2 * t - 1) :=
      (Int.add_mul p (t - p) (2 * t - 1)).symm
    have h2 : p + (t - p) = t := by omega
    rw [h2] at h1
    have h3 : t * (2 * t - 1) = t * (2 * t - 3) + 2 * t := by
      have ha := Int.mul_add t (2 * t - 3) 2
      have heq : 2 * t - 3 + 2 = 2 * t - 1 := by omega
      rw [heq] at ha
      omega
    omega
  · have hprod : (p * (2 * t - 1) - t) * ((t - p) * (2 * t - 1) - t) =
        p * (t - p) * ((2 * t - 1) * (2 * t - 1)) - 2 * t * t * (t - 1) := by
      have e1 : (p * (2 * t - 1) - t) * ((t - p) * (2 * t - 1) - t) =
          p * (2 * t - 1) * ((t - p) * (2 * t - 1)) - p * (2 * t - 1) * t -
          (t * ((t - p) * (2 * t - 1)) - t * t) := by
        rw [Int.sub_mul, Int.mul_sub (p * (2 * t - 1)), Int.mul_sub t]
      have e2 : p * (2 * t - 1) * ((t - p) * (2 * t - 1)) =
          p * (t - p) * ((2 * t - 1) * (2 * t - 1)) := by
        rw [Int.mul_assoc, Int.mul_left_comm (2 * t - 1) (t - p), ← Int.mul_assoc]
      have e3 : p * (2 * t - 1) * t + t * ((t - p) * (2 * t - 1)) = t * t * (2 * t - 1) := by
        have a1 : p * (2 * t - 1) * t = t * (p * (2 * t - 1)) := Int.mul_comm _ t
        rw [a1, ← Int.mul_add, ← Int.add_mul]
        have a2 : p + (t - p) = t := by omega
        rw [a2, Int.mul_assoc]
      have e4 : t * t * (2 * t - 1) - t * t = 2 * t * t * (t - 1) := by
        have b1 : t * t * (2 * t - 1) = t * t * (2 * t) - t * t * 1 := Int.mul_sub _ _ _
        have b2 : 2 * t * t * (t - 1) = 2 * t * t * t - 2 * t * t * 1 := Int.mul_sub _ _ _
        have b3 : t * t * (2 * t) = 2 * t * t * t := by
          calc t * t * (2 * t)
              = 2 * t * (t * t) := Int.mul_comm (t * t) (2 * t)
            _ = 2 * t * t * t := (Int.mul_assoc (2 * t) t t).symm
        have b4 : 2 * t * t = 2 * (t * t) := Int.mul_assoc 2 t t
        rw [b1, b2, b3, Int.mul_one, Int.mul_one, b4]
        omega
      omega
    have hsq : 4 * ((2 * t - 1) * (2 * t - 1)) =
        9 * t * t + (t - 2) * (t - 2) + 6 * t * (t - 2) := by
      have s1 : (2 * t - 1) * (2 * t - 1) = 4 * (t * t) - 4 * t + 1 := by
        rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
        have : 2 * t * (2 * t) = 4 * (t * t) := by
          rw [Int.mul_assoc, Int.mul_left_comm t 2 t, ← Int.mul_assoc]
          omega
        omega
      have s2 : (t - 2) * (t - 2) = t * t - 4 * t + 4 := by
        rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
        omega
      have s3 : 6 * t * (t - 2) = 6 * (t * t) - 12 * t := by
        rw [Int.mul_sub]
        have : 6 * t * t = 6 * (t * t) := Int.mul_assoc 6 t t
        omega
      have s4 : 9 * t * t = 9 * (t * t) := Int.mul_assoc 9 t t
      omega
    let q : Int := p * (t - p)
    let cDen : Int := 3 * (t - 2) * q
    have step1 : 4 * (p * (2 * t - 1) - t) * ((t - p) * (2 * t - 1) - t) * cDen =
        q * (4 * ((2 * t - 1) * (2 * t - 1))) * cDen - 8 * t * t * (t - 1) * cDen := by
      have hassoc : 4 * (p * (2 * t - 1) - t) * ((t - p) * (2 * t - 1) - t) =
          4 * ((p * (2 * t - 1) - t) * ((t - p) * (2 * t - 1) - t)) :=
        Int.mul_assoc 4 _ _
      rw [hassoc, hprod, Int.mul_sub, Int.sub_mul]
      have a1 : 4 * (q * ((2 * t - 1) * (2 * t - 1))) = q * (4 * ((2 * t - 1) * (2 * t - 1))) :=
        Int.mul_left_comm 4 q _
      have a2 : 4 * (2 * t * t * (t - 1)) = 8 * t * t * (t - 1) := by
        rw [← Int.mul_assoc, ← Int.mul_assoc, ← Int.mul_assoc]
        rfl
      rw [a1, a2]
    have step2 : 6 * t * (t - 2) * (cDen - 4 * t * (t - 1)) =
        6 * t * (t - 2) * cDen - 24 * t * t * (t - 1) * (t - 2) := by
      rw [Int.mul_sub]
      have a3 : 6 * t * (t - 2) * (4 * t * (t - 1)) = 24 * t * t * (t - 1) * (t - 2) := by
        calc 6 * t * (t - 2) * (4 * t * (t - 1))
            = 6 * t * (4 * t * (t - 1)) * (t - 2) := Int.mul_right_comm (6 * t) (t - 2) _
          _ = (6 * t * (4 * t)) * (t - 1) * (t - 2) := by
                rw [← Int.mul_assoc (6 * t) (4 * t) (t - 1)]
          _ = (6 * 4) * (t * t) * (t - 1) * (t - 2) := by
                have : 6 * t * (4 * t) = (6 * 4) * (t * t) := by
                  rw [Int.mul_assoc 6 t (4 * t), Int.mul_left_comm t 4 t, ← Int.mul_assoc 6 4]
                rw [this]
          _ = 24 * t * t * (t - 1) * (t - 2) := by
                have : (6 * 4 : Int) * (t * t) = 24 * t * t := (Int.mul_assoc 24 t t).symm
                rw [this]
      rw [a3]
    have step3 : q * (24 * t * t * (t - 1) * (t - 2)) = 8 * t * t * (t - 1) * cDen := by
      dsimp only [cDen]
      calc q * (24 * t * t * (t - 1) * (t - 2))
          = 24 * t * t * (t - 1) * (t - 2) * q := Int.mul_comm _ _
        _ = (8 * 3) * t * t * (t - 1) * (t - 2) * q := rfl
        _ = 8 * t * t * (t - 1) * (3 * (t - 2) * q) := by
            have e1 : (8 * 3) * t * t * (t - 1) = 8 * t * t * (t - 1) * 3 := by
              rw [Int.mul_right_comm 8 3 t, Int.mul_right_comm (8 * t) 3 t,
                  Int.mul_right_comm (8 * t * t) 3 (t - 1)]
            rw [e1, Int.mul_assoc (8 * t * t * (t - 1)) 3 (t - 2),
                Int.mul_assoc (8 * t * t * (t - 1)) (3 * (t - 2)) q]
    have step4 : q * ((9 * t * t + (t - 2) * (t - 2)) * cDen + 6 * t * (t - 2) * (cDen - 4 * t * (t - 1))) =
        q * (9 * t * t + (t - 2) * (t - 2) + 6 * t * (t - 2)) * cDen - q * (24 * t * t * (t - 1) * (t - 2)) := by
      rw [step2]
      have hsub1 : (9 * t * t + (t - 2) * (t - 2)) * cDen +
            (6 * t * (t - 2) * cDen - 24 * t * t * (t - 1) * (t - 2)) =
          (9 * t * t + (t - 2) * (t - 2) + 6 * t * (t - 2)) * cDen - 24 * t * t * (t - 1) * (t - 2) := by
        have hadd := Int.add_mul (9 * t * t + (t - 2) * (t - 2)) (6 * t * (t - 2)) cDen
        omega
      rw [hsub1, Int.mul_sub, ← Int.mul_assoc q]
    change 4 * (p * (2 * t - 1) - t) * ((t - p) * (2 * t - 1) - t) * cDen -
        q * ((9 * t * t + (t - 2) * (t - 2)) * cDen + 6 * t * (t - 2) * (cDen - 4 * t * (t - 1))) = 0
    rw [step1, hsq, step4, step3]
    omega
