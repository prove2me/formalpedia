-- Prove2me | solution 1 for DeGiorgi.moserExactRegPow_deriv_sq_le_const_mul_testDeriv
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:47:28.814311+00:00
-- url     : https://prove2.me/submissions/d5e7d1da-42e5-4d70-aac2-92329fe8bfff

import Definitions.hex_f5.hex_55.Def_DeGiorgi_MoserIteration_CutoffPrep_Profiles
import Definitions.hex_29.hex_d5.Def_DeGiorgi_MoserIteration_CutoffPrep_ExactRegularization
import Theorems.hex_56.hex_f4.Thm_DeGiorgi_moserExactRegPow_deriv_eq_shifted
import Theorems.hex_00.hex_c4.Thm_DeGiorgi_moserExactRegTestPow_deriv_eq_shifted

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
namespace DeGiorgi
theorem _root_.solution
    {ε N p t : ℝ} (hε : 0 < ε) (hp : 1 < p)
    (ht0 : 0 < t) (htN : t < N) :
    (deriv (moserExactRegPow ε N p) t) ^ 2 ≤
      (p ^ 2 / (4 * (p - 1))) * deriv (moserExactRegTestPow ε N p) t := by
  rw [moserExactRegPow_deriv_eq_shifted (ε := ε) (N := N) (p := p) hε ht0 htN,
    moserExactRegTestPow_deriv_eq_shifted (ε := ε) (N := N) (p := p) hε ht0 htN]
  have hbase_pos : 0 < ε + t := by linarith
  have hpow :
      ((ε + t) ^ (p / 2 - 1)) ^ 2 = (ε + t) ^ (p - 2) := by
    rw [← Real.rpow_natCast ((ε + t) ^ (p / 2 - 1)) 2, ← Real.rpow_mul hbase_pos.le]
    congr 1
    ring
  calc
    ((p / 2) * (ε + t) ^ (p / 2 - 1)) ^ 2
        = (p / 2) ^ 2 * (ε + t) ^ (p - 2) := by
            rw [mul_pow, hpow]
    _ = (p ^ 2 / 4) * (ε + t) ^ (p - 2) := by
          ring
    _ = (p ^ 2 / (4 * (p - 1))) * ((p - 1) * (ε + t) ^ (p - 2)) := by
          field_simp [show p - 1 ≠ 0 by linarith]
    _ ≤ (p ^ 2 / (4 * (p - 1))) * ((p - 1) * (ε + t) ^ (p - 2)) := by
          exact le_rfl
end DeGiorgi
