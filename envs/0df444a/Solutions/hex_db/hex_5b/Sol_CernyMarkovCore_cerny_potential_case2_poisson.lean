-- Prove2me | solution 1 for CernyMarkovCore.cerny_potential_case2_poisson
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T23:36:33.293935+00:00
-- url     : https://prove2.me/submissions/59073c19-2a88-4f6d-ad47-46a75bb95da2

import Definitions.hex_60.hex_d5.Def_CernyMarkovCore_93YRKE
import Theorems.hex_a4.hex_f7.Thm_CernyMarkovCore_binom2_pascal
import Theorems.hex_c0.hex_66.Thm_CernyMarkovCore_binom3_pascal

open CernyMarkovCore

theorem solution (g0 gl p q : Int) :
    let Q := p + q
    let deltaA := (binom3x6 (g0 + 1) - binom3x6 (gl + 1)) * Q * Q
                  + cernyWrapPsi6 0 (gl - 1) p Q - cernyWrapPsi6 (g0 - 1) 0 p Q
    let deltaB := (binom3x6 g0 - binom3x6 (gl + 1)) * Q * Q
                  + cernyWrapPsi6 0 gl p Q - cernyWrapPsi6 (g0 - 1) 0 p Q
    p * deltaA + q * deltaB = 6 * p * p * q := by
  dsimp only [cernyWrapPsi6]
  have h1 : 0 + (gl - 1) + 1 = gl := by omega
  have h2 : g0 - 1 + 0 + 1 = g0 := by omega
  have h3 : 0 + gl + 1 = gl + 1 := by omega
  rw [h1, h2, h3]
  have hp1 := binom3_pascal g0
  have hp2 := binom3_pascal gl
  have hp3 := binom2_pascal gl
  -- Simplify deltaA in terms of binom2x2 g0, binom2x2 gl, gl, p, q
  have hda : (binom3x6 (g0 + 1) - binom3x6 (gl + 1)) * (p + q) * (p + q)
      + (binom3x6 gl * (p + q) * (p + q) + 3 * (binom2x2 gl - 2 * (gl - 1)) * p * (p + q) + 6 * (gl - 1) * p * p)
      - (binom3x6 g0 * (p + q) * (p + q) + 3 * (binom2x2 g0 - 2 * 0) * p * (p + q) + 6 * 0 * p * p)
      = 3 * (binom2x2 g0 - binom2x2 gl) * q * (p + q) - 6 * (gl - 1) * p * q := by
    have step1 : (binom3x6 (g0 + 1) - binom3x6 (gl + 1)) * (p + q) * (p + q)
        + binom3x6 gl * (p + q) * (p + q) - binom3x6 g0 * (p + q) * (p + q)
        = (3 * binom2x2 g0 - 3 * binom2x2 gl) * (p + q) * (p + q) := by
      have c0 : binom3x6 (g0 + 1) - binom3x6 (gl + 1) + binom3x6 gl - binom3x6 g0
          = 3 * binom2x2 g0 - 3 * binom2x2 gl := by omega
      calc (binom3x6 (g0 + 1) - binom3x6 (gl + 1)) * (p + q) * (p + q)
           + binom3x6 gl * (p + q) * (p + q) - binom3x6 g0 * (p + q) * (p + q)
          = (binom3x6 (g0 + 1) - binom3x6 (gl + 1) + binom3x6 gl - binom3x6 g0) * (p + q) * (p + q) := by
            simp only [Int.add_mul, Int.sub_mul]
        _ = (3 * binom2x2 g0 - 3 * binom2x2 gl) * (p + q) * (p + q) := by rw [c0]
    have z0 : 6 * 0 * p * p = 0 := by simp
    have z1 : binom2x2 g0 - 2 * 0 = binom2x2 g0 := by omega
    rw [z0, z1]
    -- Use step1 and collect terms cleanly
    have eA : (3 * binom2x2 g0 - 3 * binom2x2 gl) * (p + q) * (p + q)
        + 3 * (binom2x2 gl - 2 * (gl - 1)) * p * (p + q)
        - 3 * binom2x2 g0 * p * (p + q)
        + 6 * (gl - 1) * p * p
        = 3 * (binom2x2 g0 - binom2x2 gl) * q * (p + q) - 6 * (gl - 1) * p * q := by
      generalize binom2x2 g0 = B0
      generalize binom2x2 gl = Bl
      have t1 : (3 * B0 - 3 * Bl) * (p + q) * (p + q)
          + 3 * (Bl - 2 * (gl - 1)) * p * (p + q) - 3 * B0 * p * (p + q)
          = (3 * (B0 - Bl) * q - 6 * (gl - 1) * p) * (p + q) := by
        calc (3 * B0 - 3 * Bl) * (p + q) * (p + q)
             + 3 * (Bl - 2 * (gl - 1)) * p * (p + q) - 3 * B0 * p * (p + q)
            = ((3 * B0 - 3 * Bl) * (p + q) + 3 * (Bl - 2 * (gl - 1)) * p - 3 * B0 * p) * (p + q) := by
              simp only [Int.add_mul, Int.sub_mul]
          _ = (3 * (B0 - Bl) * q - 6 * (gl - 1) * p) * (p + q) := by
              have inner : (3 * B0 - 3 * Bl) * (p + q) + 3 * (Bl - 2 * (gl - 1)) * p - 3 * B0 * p
                  = 3 * (B0 - Bl) * q - 6 * (gl - 1) * p := by
                have a1 : 3 * (Bl - 2 * (gl - 1)) * p = 3 * Bl * p - 6 * (gl - 1) * p := by
                  rw [Int.mul_sub, Int.sub_mul]
                  have : 3 * (2 * (gl - 1)) = 6 * (gl - 1) := by
                    rw [← Int.mul_assoc]; rfl
                  rw [this]
                rw [a1]
                simp only [Int.mul_add, Int.mul_sub, Int.sub_mul]
                omega
              rw [inner]
      rw [t1]
      simp only [Int.sub_mul, Int.mul_add]
      omega
    omega
  -- Simplify deltaB similarly
  have hdb : (binom3x6 g0 - binom3x6 (gl + 1)) * (p + q) * (p + q)
      + (binom3x6 (gl + 1) * (p + q) * (p + q) + 3 * (binom2x2 (gl + 1) - 2 * gl) * p * (p + q) + 6 * gl * p * p)
      - (binom3x6 g0 * (p + q) * (p + q) + 3 * (binom2x2 g0 - 2 * 0) * p * (p + q) + 6 * 0 * p * p)
      = 3 * (binom2x2 gl - binom2x2 g0) * p * (p + q) + 6 * gl * p * p := by
    have z0 : 6 * 0 * p * p = 0 := by simp
    have z1 : binom2x2 g0 - 2 * 0 = binom2x2 g0 := by omega
    have z2 : binom2x2 (gl + 1) - 2 * gl = binom2x2 gl := by omega
    rw [z0, z1, z2]
    have c0 : (binom3x6 g0 - binom3x6 (gl + 1)) * (p + q) * (p + q)
        + binom3x6 (gl + 1) * (p + q) * (p + q) - binom3x6 g0 * (p + q) * (p + q) = 0 := by
      simp only [Int.sub_mul]; omega
    have c1 : 3 * binom2x2 gl * p * (p + q) - 3 * binom2x2 g0 * p * (p + q)
        = 3 * (binom2x2 gl - binom2x2 g0) * p * (p + q) := by
      simp only [Int.sub_mul, Int.mul_sub]
    omega
  rw [hda, hdb]
  generalize binom2x2 g0 = B0
  generalize binom2x2 gl = Bl
  have m1 : p * (3 * (B0 - Bl) * q * (p + q) - 6 * (gl - 1) * p * q)
      = 3 * (B0 - Bl) * p * q * (p + q) - 6 * (gl - 1) * p * p * q := by
    rw [Int.mul_sub]
    have r1 : p * (3 * (B0 - Bl) * q * (p + q)) = 3 * (B0 - Bl) * p * q * (p + q) := by
      calc p * (3 * (B0 - Bl) * q * (p + q))
          = (p * (3 * (B0 - Bl) * q)) * (p + q) := (Int.mul_assoc _ _ _).symm
        _ = ((3 * (B0 - Bl)) * p * q) * (p + q) := by
            have : p * (3 * (B0 - Bl) * q) = 3 * (B0 - Bl) * p * q := by
              rw [← Int.mul_assoc, Int.mul_comm p (3 * (B0 - Bl))]
            rw [this]
    have r2 : p * (6 * (gl - 1) * p * q) = 6 * (gl - 1) * p * p * q := by
      calc p * (6 * (gl - 1) * p * q)
          = (p * (6 * (gl - 1) * p)) * q := (Int.mul_assoc _ _ _).symm
        _ = (6 * (gl - 1) * p * p) * q := by
            have : p * (6 * (gl - 1) * p) = 6 * (gl - 1) * p * p := by
              rw [Int.mul_comm p (6 * (gl - 1) * p)]
            rw [this]
    rw [r1, r2]
  have m2 : q * (3 * (Bl - B0) * p * (p + q) + 6 * gl * p * p)
      = -(3 * (B0 - Bl) * p * q * (p + q)) + 6 * gl * p * p * q := by
    rw [Int.mul_add]
    have r1 : q * (3 * (Bl - B0) * p * (p + q)) = -(3 * (B0 - Bl) * p * q * (p + q)) := by
      have s0 : Bl - B0 = -(B0 - Bl) := by omega
      rw [s0]
      simp only [Int.mul_neg, Int.neg_mul]
      apply congrArg Neg.neg
      calc q * (3 * (B0 - Bl) * p * (p + q))
          = (q * (3 * (B0 - Bl) * p)) * (p + q) := (Int.mul_assoc _ _ _).symm
        _ = (3 * (B0 - Bl) * p * q) * (p + q) := by
            rw [Int.mul_comm q (3 * (B0 - Bl) * p)]
    have r2 : q * (6 * gl * p * p) = 6 * gl * p * p * q := Int.mul_comm _ _
    rw [r1, r2]
  rw [m1, m2]
  have m3 : 6 * gl * p * p * q - 6 * (gl - 1) * p * p * q = 6 * p * p * q := by
    calc 6 * gl * p * p * q - 6 * (gl - 1) * p * p * q
        = (6 * gl - 6 * (gl - 1)) * p * p * q := by
          simp only [Int.sub_mul]
      _ = 6 * p * p * q := by
          have : 6 * gl - 6 * (gl - 1) = 6 := by omega
          rw [this]
  omega
