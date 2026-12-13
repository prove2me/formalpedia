-- Prove2me | solution 3 for DualChowExtensions.wd_barrier_realizable_inversive_plane_q23_cert
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:46:16.136803+00:00
-- url     : https://prove2.me/submissions/2f5245c7-fdb4-4a98-9b19-bda4a676aaa1

import Mathlib
import Definitions.hex_1d.hex_a2.Def_DualChowExtensionsSharp_915APP

open DualChowExtensions
theorem solution :
    let c530_3 : Int := (530 * 529 * 528) / 6
    let c24_3  : Int := (24 * 23 * 22) / 6
    let W0 : Int := 3378056
    let W1 : Int := 740168
    let D0 : Int := 4326047
    let D1 : Int := 948519
    let c0 : Int := 3378056
    let c1 : Int := 5346584
    let A0 : Int := 3238400
    let A1 : Int := 19427606
    let A2 : Int := 5274566
    c530_3 = 12190 * c24_3
    ∧ W1 * D0 - W0 * D1 = -2148743168
    ∧ W1 * D0 < W0 * D1
    ∧ A0 * (c1 * c1) - A1 * (c0 * c1) + A2 * (c0 * c0) < 0 := by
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
