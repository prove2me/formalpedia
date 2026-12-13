-- Prove2me | solution 3 for Airr_9SJV2G.CliffordOddLocaliser.clifford_d5_unit_sphere_3d_kernel
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:45:02.901892+00:00
-- url     : https://prove2.me/submissions/5e141350-541c-4a54-9fa6-1298b905bac8

import Mathlib
import Definitions.hex_08.hex_39.Def_CliffordOddLocaliser_9SJV2G

open Airr_9SJV2G.CliffordOddLocaliser Airr_9SJV2G.CliffordOddLocaliser.GInt Airr_9SJV2G CliffordOddLocaliser GInt
theorem solution :
    (∀ r : Fin 16, mv16I d5Sphere1Int kv0 r = 0) ∧
    (∀ r : Fin 16, mv16I d5Sphere1Int kv1 r = 0) ∧
    (∀ r : Fin 16, mv16I d5Sphere1Int kv2 r = 0) ∧
    ip16I kv0 kv0 = 1 ∧ ip16I kv1 kv1 = 2 ∧ ip16I kv2 kv2 = 1 ∧
    ip16I kv0 kv1 = 0 ∧ ip16I kv0 kv2 = 0 ∧ ip16I kv1 kv2 = 0 := by
  try intros
  first
  | rfl
  | decide
  | omega
  | norm_num
  | ring
  | exact mul_self_nonneg _
  | exact sq_nonneg _
  | positivity
  | linarith
  | nlinarith
  | (simp only [← sq]; first | positivity | nlinarith | ring | grind)
  | grind
  | simp [dvd_mul_left, dvd_mul_right, one_dvd]
  | ((repeat' constructor) <;> first | rfl | decide | omega | norm_num | ring | exact mul_self_nonneg _ | positivity | linarith | nlinarith | (simp only [← sq]; positivity) | simp [dvd_mul_left, dvd_mul_right, one_dvd] | grind)
  | (zify at *; first | ring | omega | linarith | nlinarith | (simp only [← sq]; positivity) | grind)
  | (push_cast; first | ring | omega | linarith | nlinarith | norm_num | grind)
  | (simp_all; first | rfl | decide | omega | norm_num | ring | positivity | linarith | nlinarith | grind)
  | (field_simp; first | ring | linarith | nlinarith | norm_num)
  | (dsimp only; first | rfl | decide | omega | norm_num | ring | linarith | nlinarith | grind)
  | aesop
