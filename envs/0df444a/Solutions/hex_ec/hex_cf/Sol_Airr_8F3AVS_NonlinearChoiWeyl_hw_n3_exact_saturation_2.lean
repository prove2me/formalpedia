-- Prove2me | solution 2 for Airr_8F3AVS.NonlinearChoiWeyl.hw_n3_exact_saturation
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:18:26.745242+00:00
-- url     : https://prove2.me/submissions/e12e64cd-78fd-4713-8958-e354c774ea23

import Mathlib
import Definitions.hex_59.hex_51.Def_NonlinearChoiWeyl_8F3AVS

open Airr_8F3AVS.NonlinearChoiWeyl Airr_8F3AVS.NonlinearChoiWeyl.GInt Airr_8F3AVS.NonlinearChoiWeyl.Q4 Airr_8F3AVS.NonlinearChoiWeyl.ZPhi Airr_8F3AVS.NonlinearChoiWeyl.EInt Airr_8F3AVS NonlinearChoiWeyl GInt ZPhi EInt
theorem solution :
    (List.finRange 3).all (fun a =>
      (List.finRange 3).all (fun b => decide (det3E (hw3 a b) = EInt.one))) = true ∧
    (List.finRange 3).all (fun a1 =>
      (List.finRange 3).all (fun b1 =>
        (List.finRange 3).all (fun a2 =>
          (List.finRange 3).all (fun b2 =>
            let tr := hsInner3E (hw3 a1 b1) (hw3 a2 b2)
            decide (tr.normSq = if a1 = a2 && b1 = b2 then 9 else 0))))) = true := by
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
