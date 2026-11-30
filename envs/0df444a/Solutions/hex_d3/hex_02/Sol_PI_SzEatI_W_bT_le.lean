-- Prove2me | solution 1 for PI.SzEatI.W.bT_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T12:26:45.348046+00:00
-- url     : https://prove2.me/submissions/4064cacf-8362-4305-bf24-992a28cd6b70

import Definitions.hex_b7.hex_0f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SizeAbsorption_Development
import Definitions.hex_32.hex_c6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SizeAbsorption_BDivXNonneg
import Theorems.hex_5b.hex_e6.Thm_PI_SzEatI_W_x_one_le
import Theorems.hex_3f.hex_a3.Thm_PI_SzEatI_W_x_pos
import Theorems.hex_d5.hex_ac.Thm_P2M_PI_SzEatI_W_b__pos_fa57f353c755

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.SzEatI PI.SzEatI.W
open Formalism.BasicNotions Formalism.MainNotions.G
variable {D : D7} (L : SizeData₂ D)
namespace PI.SzEatI.W
theorem _root_.solution (hSz : Formalism.MainNotions.SizesAt L) (t : D.host.TT) : (L.bT t : ℝ) ≤ 2 * L.sc.b' := by
  obtain ⟨-, -, -, -, -, -, -, -, hLa, hRho, hBot, -⟩ := hSz
  have hx := x_pos L
  have hLa0 : 0 ≤ L.LaG := le_trans (Real.rpow_nonneg hx.le _) hLa.1
  set q := Formalism.MainNotions.szNst L * L.sc.x ^ L.sc.eps * L.LaG / (D.R.k : ℝ) with hq
  have h2 : 0 ≤ L.sc.x ^ Formalism.MainNotions.szTh L * Real.log L.sc.x * L.LaG / (D.R.k : ℝ) :=
    div_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg hx.le _) (Real.log_nonneg (x_one_le L))) hLa0)
      (Nat.cast_nonneg _)
  have h3 : L.sc.x ^ (-2 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (x_one_le L) (by norm_num)
  have h4 : 4 * Formalism.MainNotions.szNst L * L.sc.x ^ L.sc.eps * L.LaG / (D.R.k : ℝ) = 4 * q := by
    rw [hq]; ring
  have hR := hRho
  unfold Formalism.MainNotions.SizeRho at hR
  rw [h4] at hR
  have hq1 : q ≤ 1 := by linarith
  have hB := hBot t
  have h5 : Formalism.MainNotions.szNst L * L.sc.x ^ L.sc.eps * L.LaG * L.sc.b' / (D.R.k : ℝ) = q * L.sc.b' := by
    rw [hq]; ring
  rw [h5] at hB
  have h6 : q * L.sc.b' ≤ L.sc.b' := mul_le_of_le_one_left (b'_pos L).le hq1
  linarith
end PI.SzEatI.W
