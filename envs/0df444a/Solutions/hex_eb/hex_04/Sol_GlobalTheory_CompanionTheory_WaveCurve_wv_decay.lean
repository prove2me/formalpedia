-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WaveCurve.wv_decay
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T01:13:47.373032+00:00
-- url     : https://prove2.me/submissions/578681ba-029f-4089-985c-f5a2bdd2c78f

import Mathlib
import Definitions.hex_e5.hex_53.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_FriedrichsKernels_Friedrichs
import Definitions.hex_4e.hex_98.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FunctionalCalculusCurve
import Theorems.hex_3a.hex_be.Thm_GlobalTheory_CompanionTheory_WaveCurve_sg_norm
import Theorems.hex_c1.hex_42.Thm_GlobalTheory_CompanionTheory_WaveCurve_norm_wv_le
import Theorems.hex_c2.hex_b0.Thm_GlobalTheory_CompanionTheory_WaveCurve_base_le
import Theorems.hex_67.hex_71.Thm_GlobalTheory_CompanionTheory_WaveCurve_wv_bound

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Filter Topology Asymptotics
open scoped ZeroAtInfty
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WaveCurve
open PositivityTheory.RgBcC.Fc
local notation "sg(" y ")" => (((y : ℝ) : ℂ) ^ (1 / 2 : ℂ))
namespace GlobalTheory.CompanionTheory.WaveCurve
theorem _root_.solution (c : ℝ) {N j : ℕ} (hj : j + 1 ≤ 4 * N) (t y : ℝ) :
    ‖wv c N j t y‖ ≤ 2 * Real.exp (|t| * Real.sqrt (max (c + 1) 0)) * (1 + Real.sqrt |y|)⁻¹ := by
  set B := Real.exp (|t| * Real.sqrt (max (c + 1) 0)) with hB
  have h0 : ‖wv c N j t y‖ ≤ B := wv_bound c (by omega) t y
  have h1 : ‖wv c N j t y‖ * ‖sg(y)‖ ≤ B := by
    refine le_trans ?_ (base_le c hj t y)
    have := mul_le_mul_of_nonneg_right (norm_wv_le c N j t y) (norm_nonneg (sg(y)))
    refine this.trans (le_of_eq ?_)
    ring
  rw [sg_norm] at h1
  have hp : 0 < 1 + Real.sqrt |y| := by positivity
  rw [← div_eq_mul_inv, le_div_iff₀ hp]
  nlinarith
end GlobalTheory.CompanionTheory.WaveCurve
