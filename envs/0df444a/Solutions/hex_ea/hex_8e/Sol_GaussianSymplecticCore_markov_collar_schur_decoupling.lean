-- Prove2me | solution 1 for GaussianSymplecticCore.markov_collar_schur_decoupling
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T03:35:47.431926+00:00
-- url     : https://prove2.me/submissions/64f3cb9f-895f-40bb-b918-03cf1b7a2f18

import Definitions.hex_af.hex_17.Def_GaussianSymplecticCore_8G2ARP

open GaussianSymplecticCore

theorem solution (A B C D E u v w : Int) :
    (A * E) * (A * (u * u) + 2 * B * (u * v) + C * (v * v) + 2 * D * (v * w) + E * (w * w)) =
      E * ((A * u + B * v) * (A * u + B * v)) +
      A * ((E * w + D * v) * (E * w + D * v)) +
      (A * E * C - E * (B * B) - A * (D * D)) * (v * v) := by
  have h1 : (A * u + B * v) * (A * u + B * v) =
      A * A * (u * u) + 2 * (A * B * (u * v)) + B * B * (v * v) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]
    have t1 : A * u * (A * u) = A * A * (u * u) := by simp only [Int.mul_assoc, Int.mul_left_comm]
    have t2 : A * u * (B * v) = A * B * (u * v) := by simp only [Int.mul_assoc, Int.mul_left_comm]
    have t3 : B * v * (A * u) = A * B * (u * v) := by
      simp only [Int.mul_assoc, Int.mul_left_comm]
      rw [Int.mul_comm v u]
    have t4 : B * v * (B * v) = B * B * (v * v) := by simp only [Int.mul_assoc, Int.mul_left_comm]
    rw [t1, t2, t3, t4]; omega
  have h2 : (E * w + D * v) * (E * w + D * v) =
      E * E * (w * w) + 2 * (E * D * (v * w)) + D * D * (v * v) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]
    have t1 : E * w * (E * w) = E * E * (w * w) := by simp only [Int.mul_assoc, Int.mul_left_comm]
    have t2 : E * w * (D * v) = E * D * (v * w) := by
      simp only [Int.mul_assoc, Int.mul_left_comm]
      rw [Int.mul_comm w v]
    have t3 : D * v * (E * w) = E * D * (v * w) := by simp only [Int.mul_assoc, Int.mul_left_comm]
    have t4 : D * v * (D * v) = D * D * (v * v) := by simp only [Int.mul_assoc, Int.mul_left_comm]
    rw [t1, t2, t3, t4]; omega
  rw [h1, h2]
  simp only [Int.mul_add, Int.sub_mul]
  have e1 : A * E * (A * (u * u)) = E * (A * A * (u * u)) := by
    simp only [Int.mul_assoc, Int.mul_left_comm]
  have e2 : A * E * (2 * B * (u * v)) = E * (2 * (A * B * (u * v))) := by
    simp only [Int.mul_assoc, Int.mul_left_comm]
  have e3 : A * E * (C * (v * v)) = A * E * C * (v * v) := by
    simp only [Int.mul_assoc]
  have e4 : A * E * (2 * D * (v * w)) = A * (2 * (E * D * (v * w))) := by
    simp only [Int.mul_assoc, Int.mul_left_comm]
  have e5 : A * E * (E * (w * w)) = A * (E * E * (w * w)) := by
    simp only [Int.mul_assoc, Int.mul_left_comm]
  have e6 : E * (B * B * (v * v)) = E * (B * B) * (v * v) := by
    simp only [Int.mul_assoc]
  have e7 : A * (D * D * (v * v)) = A * (D * D) * (v * v) := by
    simp only [Int.mul_assoc]
  rw [e1, e2, e3, e4, e5, e6, e7]
  omega
