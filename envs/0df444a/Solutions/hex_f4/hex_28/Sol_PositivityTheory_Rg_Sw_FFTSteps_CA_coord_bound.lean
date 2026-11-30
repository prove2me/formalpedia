-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.FFTSteps.CA.coord_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T13:07:15.396654+00:00
-- url     : https://prove2.me/submissions/86d788dd-0a42-4c2a-8211-bb97313645ca

import Mathlib
import Definitions.hex_c4.hex_dd.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GaussianPlaneIntegrals_AssemblyAlt
import Definitions.hex_fb.hex_d5.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GaussianPlaneIntegrals_CycAvgA
import Theorems.hex_06.hex_c8.Thm_P2M_PositivityTheory_Rg_Sw_FFTSteps_CA_sq_nonneg__4cabea764ab7
import Theorems.hex_cd.hex_bf.Thm_PositivityTheory_Rg_Sw_FFTSteps_CA_norm_le_sq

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
theorem _root_.solution {δ : ℝ} (hδ : 0 < δ) (x : Fin m → Fin n → ℂ) (a : Fin m) (i : Fin n) :
    ‖x a i‖ ≤ (1 + 1 / δ) * Real.exp (δ * sq x) := by
  have h1 : ‖x a i‖ ≤ 1 + ‖x a i‖ ^ 2 := by nlinarith [sq_nonneg (‖x a i‖ - 1), norm_nonneg (x a i)]
  have h2 := norm_le_sq x a i
  have h3 : 1 + δ * sq x ≤ Real.exp (δ * sq x) := by linarith [Real.add_one_le_exp (δ * sq x)]
  have h4 : 0 ≤ sq x := sq_nonneg' x
  have h5 : 1 ≤ Real.exp (δ * sq x) := Real.one_le_exp (by positivity)
  have h6 : sq x ≤ Real.exp (δ * sq x) / δ := by
    rw [le_div_iff₀ hδ]; nlinarith
  calc ‖x a i‖ ≤ 1 + sq x := by linarith
    _ ≤ Real.exp (δ * sq x) + Real.exp (δ * sq x) / δ := by linarith
    _ = (1 + 1 / δ) * Real.exp (δ * sq x) := by ring
end PositivityTheory.Rg.Sw.FFTSteps.CA
