-- Prove2me | solution 2 for Airr_9SJV2G.CliffordOddLocaliser.odd_localiser_pythagorean_commutator_saturation
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:45:00.763313+00:00
-- url     : https://prove2.me/submissions/82f36356-2f31-46a2-9528-5f669edeeaeb

import Mathlib
import Definitions.hex_08.hex_39.Def_CliffordOddLocaliser_9SJV2G

open Airr_9SJV2G.CliffordOddLocaliser Airr_9SJV2G.CliffordOddLocaliser.GInt Airr_9SJV2G CliffordOddLocaliser GInt
theorem solution :
    let d0 : Int := 6
    let d1 : Int := -3
    let d2 : Int := -3
    let K2 : Int := 2
    let mu2 : Int := 1
    d0 + d1 + d2 = 0 ∧
    d0 = 2 * (K2 + mu2) ∧
    d0 + (-d1) + (-d2) = 4 * (K2 + mu2) ∧
    d0 * d0 + d1 * d1 + d2 * d2 = 6 * (K2 + mu2) * (K2 + mu2) := by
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
