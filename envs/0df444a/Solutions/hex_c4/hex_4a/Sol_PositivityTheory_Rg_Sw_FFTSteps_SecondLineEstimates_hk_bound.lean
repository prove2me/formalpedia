-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.FFTSteps.SecondLineEstimates.hk_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T13:19:51.523133+00:00
-- url     : https://prove2.me/submissions/e11fc50b-e83b-4938-8331-ec0a8c0d9bf5

import Definitions.hex_5e.hex_3f.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GaussianPlaneIntegrals_SecLineB
import Definitions.hex_ba.hex_47.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GaussianPlaneIntegrals_SecLine
import Theorems.hex_eb.hex_90.Thm_PositivityTheory_Rg_Sw_FFTSteps_SecondLineEstimates_norm_gs
import Theorems.hex_0a.hex_3c.Thm_P2M_PositivityTheory_Rg_Sw_FFTSteps_SecondLineEstimates_sq_nonneg__1d5208d698db
import Theorems.hex_e1.hex_62.Thm_PositivityTheory_Rg_Sw_FFTSteps_SecondLineEstimates_kb_nonneg
import Theorems.hex_9f.hex_cd.Thm_PositivityTheory_Rg_Sw_FFTSteps_SecondLineEstimates_norm_trace_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory MvPolynomial Filter Topology
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.FFTSteps
open PositivityTheory.Rg.Sw.FFTSteps.SecondLineEstimates
variable {m n : ℕ}
variable (ε : Fin m → Bool) (c t : ℝ) (P : PX m n) (b : Matrix (Fin n) (Fin n) ℂ)
namespace PositivityTheory.Rg.Sw.FFTSteps.SecondLineEstimates
theorem _root_.solution (Cp : ℝ) (hCp : 0 ≤ Cp) (D : ℕ) (hP : ∀ x, ‖evX P x‖ ≤ Cp * (1 + sq x) ^ D) (k : ℕ)
    (x : Fin m → Fin n → ℂ) :
    ‖hk ε c t P b k x‖ ≤ Cp * (|t| * kb b) ^ k * ((1 + sq x) ^ (D + k) * Real.exp (-c * sq x)) := by
  have hs := sq_nonneg' x
  have hkb := kb_nonneg b
  have hT : ‖Complex.I * t * (b * gramX ε x).trace‖ ≤ |t| * kb b * (1 + sq x) := by
    rw [norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, one_mul]
    calc |t| * ‖(b * gramX ε x).trace‖ ≤ |t| * (kb b * sq x) :=
          mul_le_mul_of_nonneg_left (norm_trace_le ε b x) (abs_nonneg _)
      _ ≤ |t| * (kb b * (1 + sq x)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) hkb) (abs_nonneg _)
      _ = |t| * kb b * (1 + sq x) := by ring
  unfold hk
  rw [norm_mul, norm_mul, norm_pow, norm_gs]
  calc ‖evX P x‖ * Real.exp (-c * sq x) * ‖Complex.I * t * (b * gramX ε x).trace‖ ^ k
      ≤ Cp * (1 + sq x) ^ D * Real.exp (-c * sq x) * (|t| * kb b * (1 + sq x)) ^ k :=
        mul_le_mul (mul_le_mul_of_nonneg_right (hP x) (Real.exp_pos _).le)
          (pow_le_pow_left₀ (norm_nonneg _) hT k) (by positivity) (by positivity)
    _ = Cp * (|t| * kb b) ^ k * ((1 + sq x) ^ (D + k) * Real.exp (-c * sq x)) := by
        rw [mul_pow (|t| * kb b), pow_add]; ring
end PositivityTheory.Rg.Sw.FFTSteps.SecondLineEstimates
