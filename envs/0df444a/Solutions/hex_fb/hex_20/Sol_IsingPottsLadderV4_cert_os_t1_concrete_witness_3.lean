-- Prove2me | solution 3 for IsingPottsLadderV4.cert_os_t1_concrete_witness
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:45:27.204537+00:00
-- url     : https://prove2.me/submissions/3084d484-376a-4a51-9437-46ddc1d08f0d

import Mathlib
import Definitions.hex_d1.hex_ae.Def_IsingPottsLadderV4_80HRKH

open IsingPottsLadderV4
theorem solution :
    let W : Bool → Nat → Int := fun s i => if s then 5 + 2 * (i : Int) else 3 + (i : Int)
    osPairing W (osNullVec W false 1) (osNullVec W false 1) 2 = 0 ∧
    osPairing W (osNullVec W true 1) (osNullVec W true 1) 2 = 0 ∧
    osPairing W (fun s i => if s = false ∧ i = 0 then 1 else 0)
                (fun s i => if s = false ∧ i = 0 then 1 else 0) 2 = 9 := by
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
