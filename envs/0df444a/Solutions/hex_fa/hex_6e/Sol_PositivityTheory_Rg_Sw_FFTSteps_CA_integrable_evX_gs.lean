-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.FFTSteps.CA.integrable_evX_gs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T13:25:36.078469+00:00
-- url     : https://prove2.me/submissions/5050e396-bc78-44e8-97c7-af6168f574bf

import Mathlib
import Definitions.hex_c4.hex_dd.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GaussianPlaneIntegrals_AssemblyAlt
import Definitions.hex_fb.hex_d5.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GaussianPlaneIntegrals_CycAvgA
import Theorems.hex_da.hex_7b.Thm_PositivityTheory_Rg_Sw_FFTSteps_CA_gs_eq
import Theorems.hex_02.hex_bd.Thm_PositivityTheory_Rg_Sw_FFTSteps_CA_continuous_evX
import Theorems.hex_c7.hex_aa.Thm_PositivityTheory_Rg_Sw_FFTSteps_CA_continuous_gs
import Theorems.hex_61.hex_aa.Thm_PositivityTheory_Rg_Sw_FFTSteps_CA_exp_bound
import Theorems.hex_17.hex_b4.Thm_PositivityTheory_Rg_Sw_FFTSteps_CA_integrable_exp_sq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory MvPolynomial
open scoped Matrix
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.FFTSteps PositivityTheory.Rg.Sw.FFTSteps.CA
variable {m n : ℕ}
namespace PositivityTheory.Rg.Sw.FFTSteps.CA
theorem _root_.solution {c : ℝ} (hc : 0 < c) (P : PX m n) : Integrable (fun x => evX P x * gs c x) := by
  obtain ⟨C, hC⟩ := exp_bound P (c / 2) (by linarith)
  refine Integrable.mono' ((integrable_exp_sq (b := c / 2) (by linarith)).const_mul C)
    ((continuous_evX P).mul (continuous_gs c)).aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
  rw [norm_mul, gs_eq, Complex.norm_exp, Complex.neg_re, Complex.ofReal_re]
  calc ‖evX P x‖ * Real.exp (-(c * sq x)) ≤ C * Real.exp (c / 2 * sq x) * Real.exp (-(c * sq x)) :=
        mul_le_mul_of_nonneg_right (hC x) (Real.exp_pos _).le
    _ = C * Real.exp (-(c / 2 * sq x)) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring
end PositivityTheory.Rg.Sw.FFTSteps.CA
