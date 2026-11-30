-- Prove2me | solution 1 for GlobalTheory.ConstCompare.log_abs_discr_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T00:08:55.396917+00:00
-- url     : https://prove2.me/submissions/9999eee6-07c9-4eb1-a0ec-069d2fd29a0c

import Mathlib
import Definitions.hex_ac.hex_d2.Def_Formalism_SharpRestriction_Divisibility_WeightAlgebra
import Definitions.hex_13.hex_83.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_DimensionConstantBounds
import Definitions.hex_1c.hex_57.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_XLeOfSqLeFMulR
import Theorems.hex_50.hex_ed.Thm_GlobalTheory_ConstCompare_six_le_r
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_aa.hex_43.Thm_GlobalTheory_IndefiniteRowSideFullHecke_DimensionConstantBounds_f_pos


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ConstCompare
open Formalism.BasicNotions Formalism.MainNotions NumberField
open GlobalTheory.IndefiniteRowSideFullHecke
variable {D : D7}
namespace GlobalTheory.ConstCompare
theorem _root_.solution (L : SizeData₂ D) {C : ℝ} (hC : 1 ≤ C)
    (h : logdE D / (2 * (D.R.f : ℝ)) + |L.logDerivativeAtOne| ≤ 2 * L.sc.L) :
    Real.log |((discr D.host.E : ℤ) : ℝ)| ≤ C * ((D.R.f : ℝ) * D.R.r * L.sc.L) := by
  have hf : (0 : ℝ) < D.R.f := by exact_mod_cast DimensionConstantBounds.f_pos D
  have hr : (6 : ℝ) ≤ D.R.r := by exact_mod_cast six_le_r D
  have hL : 0 < L.sc.L := Real.rpow_pos_of_pos (by linarith [L.sc.one_lt_alt]) _
  have h4 : logdE D / (2 * (D.R.f : ℝ)) ≤ 2 * L.sc.L := by linarith [abs_nonneg L.logDerivativeAtOne]
  rw [div_le_iff₀ (by positivity)] at h4
  have h5 : 0 < (D.R.f : ℝ) * L.sc.L := by positivity
  have h6 : (4 : ℝ) ≤ C * D.R.r := by nlinarith
  change logdE D ≤ _
  nlinarith [mul_le_mul_of_nonneg_right h6 h5.le]
end GlobalTheory.ConstCompare
