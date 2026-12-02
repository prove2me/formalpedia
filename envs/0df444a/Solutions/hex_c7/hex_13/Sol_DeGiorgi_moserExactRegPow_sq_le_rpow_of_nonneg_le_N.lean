-- Prove2me | solution 1 for DeGiorgi.moserExactRegPow_sq_le_rpow_of_nonneg_le_N
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:45:40.473149+00:00
-- url     : https://prove2.me/submissions/61034906-c4f6-459f-9e6b-1b84516088a9

import Definitions.hex_f5.hex_55.Def_DeGiorgi_MoserIteration_CutoffPrep_Profiles
import Definitions.hex_29.hex_d5.Def_DeGiorgi_MoserIteration_CutoffPrep_ExactRegularization
import Theorems.hex_86.hex_48.Thm_DeGiorgi_moserExactRegPow_nonneg_of_nonneg_le_N
import Theorems.hex_22.hex_bf.Thm_DeGiorgi_moserExactRegPow_le_rpow_of_nonneg_le_N

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
namespace DeGiorgi
theorem _root_.solution
    {ε N p t : ℝ} (hε : 0 < ε) (ht0 : 0 ≤ t) (htN : t ≤ N) (hp : 1 < p) :
    moserExactRegPow ε N p t ^ 2 ≤ (ε + t) ^ p := by
  have hp0 : 0 < p := by linarith
  have hle := moserExactRegPow_le_rpow_of_nonneg_le_N (ε := ε) (N := N) (p := p) hε ht0 htN hp0
  have hnn := moserExactRegPow_nonneg_of_nonneg_le_N (ε := ε) (N := N) (p := p) hε ht0 htN (by linarith)
  have hbase : 0 ≤ ε + t := by linarith
  calc
    moserExactRegPow ε N p t ^ 2 ≤ ((ε + t) ^ (p / 2)) ^ 2 := sq_le_sq' (by linarith) hle
    _ = (ε + t) ^ p := by
      rw [← Real.rpow_natCast ((ε + t) ^ (p / 2)) 2, ← Real.rpow_mul hbase]
      congr 1
      ring
end DeGiorgi
