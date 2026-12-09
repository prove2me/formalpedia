-- Prove2me | solution 1 for TorusFiniteDiffCore.crt_constructive_and_unique
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T02:36:57.300261+00:00
-- url     : https://prove2.me/submissions/7c9629e9-302e-4d88-95f3-1bb72bc07225

import Definitions.hex_0e.hex_5f.Def_TorusFiniteDiffCore_8YK9DC

open TorusFiniteDiffCore

theorem solution (m n u v a b : Int) (hbez : u * m + v * n = 1) :
    let x := a * v * n + b * u * m
    (∃ k1 : Int, x - a = m * k1) ∧
    (∃ k2 : Int, x - b = n * k2) ∧
    (∀ y : Int, (∃ q1 : Int, y - a = m * q1) → (∃ q2 : Int, y - b = n * q2) →
      ∃ q : Int, y - x = (m * n) * q) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨b * u - a * u, ?_⟩
    have hvn : v * n = 1 - u * m := by omega
    have h1 : a * v * n = a * (v * n) := Int.mul_assoc a v n
    rw [h1, hvn, Int.mul_sub, Int.mul_one]
    have h2 : a * (u * m) = m * (a * u) := by
      rw [← Int.mul_assoc, Int.mul_comm (a * u) m]
    have h3 : b * u * m = m * (b * u) := Int.mul_comm (b * u) m
    rw [h2, h3, Int.mul_sub]
    omega
  · refine ⟨a * v - b * v, ?_⟩
    have hum : u * m = 1 - v * n := by omega
    have h1 : b * u * m = b * (u * m) := Int.mul_assoc b u m
    rw [h1, hum, Int.mul_sub, Int.mul_one]
    have h2 : b * (v * n) = n * (b * v) := by
      rw [← Int.mul_assoc, Int.mul_comm (b * v) n]
    have h3 : a * v * n = n * (a * v) := Int.mul_comm (a * v) n
    rw [h2, h3, Int.mul_sub]
    omega
  · intro y ⟨q1, hq1⟩ ⟨q2, hq2⟩
    -- Let d = y - x. Since m | (y - a) and m | (x - a), m | d; similarly n | d.
    -- Then d = d * (u*m + v*n) = (m*n) * (v*d1 + u*d2).
    have hvn : v * n = 1 - u * m := by omega
    have hum : u * m = 1 - v * n := by omega
    have hxm : (a * v * n + b * u * m) - a = m * (b * u - a * u) := by
      have h1 : a * v * n = a * (v * n) := Int.mul_assoc a v n
      rw [h1, hvn, Int.mul_sub, Int.mul_one]
      have h2 : a * (u * m) = m * (a * u) := by rw [← Int.mul_assoc, Int.mul_comm (a * u) m]
      have h3 : b * u * m = m * (b * u) := Int.mul_comm (b * u) m
      rw [h2, h3, Int.mul_sub]; omega
    have hxn : (a * v * n + b * u * m) - b = n * (a * v - b * v) := by
      have h1 : b * u * m = b * (u * m) := Int.mul_assoc b u m
      rw [h1, hum, Int.mul_sub, Int.mul_one]
      have h2 : b * (v * n) = n * (b * v) := by rw [← Int.mul_assoc, Int.mul_comm (b * v) n]
      have h3 : a * v * n = n * (a * v) := Int.mul_comm (a * v) n
      rw [h2, h3, Int.mul_sub]; omega
    let x := a * v * n + b * u * m
    let d1 := q1 - (b * u - a * u)
    let d2 := q2 - (a * v - b * v)
    have hdm : y - x = m * d1 := by
      have : y - x = (y - a) - (x - a) := by omega
      rw [this, hq1, hxm, ← Int.mul_sub]
    have hdn : y - x = n * d2 := by
      have : y - x = (y - b) - (x - b) := by omega
      rw [this, hq2, hxn, ← Int.mul_sub]
    refine ⟨u * d2 + v * d1, ?_⟩
    have h1 : y - x = (y - x) * (u * m + v * n) := by rw [hbez, Int.mul_one]
    rw [h1, Int.mul_add]
    have ht1 : (y - x) * (u * m) = (m * n) * (u * d2) := by
      rw [hdn]
      calc (n * d2) * (u * m)
          = n * (d2 * (u * m)) := Int.mul_assoc _ _ _
        _ = n * ((u * m) * d2) := by rw [Int.mul_comm d2 (u * m)]
        _ = n * (m * (u * d2)) := by rw [Int.mul_comm u m, Int.mul_assoc]
        _ = (n * m) * (u * d2) := (Int.mul_assoc _ _ _).symm
        _ = (m * n) * (u * d2) := by rw [Int.mul_comm n m]
    have ht2 : (y - x) * (v * n) = (m * n) * (v * d1) := by
      rw [hdm]
      calc (m * d1) * (v * n)
          = m * (d1 * (v * n)) := Int.mul_assoc _ _ _
        _ = m * ((v * n) * d1) := by rw [Int.mul_comm d1 (v * n)]
        _ = m * (n * (v * d1)) := by rw [Int.mul_comm v n, Int.mul_assoc]
        _ = (m * n) * (v * d1) := (Int.mul_assoc _ _ _).symm
    rw [ht1, ht2, ← Int.mul_add]
