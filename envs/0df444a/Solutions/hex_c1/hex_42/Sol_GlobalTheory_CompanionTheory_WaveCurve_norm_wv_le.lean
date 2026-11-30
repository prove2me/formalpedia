-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WaveCurve.norm_wv_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T00:50:59.056012+00:00
-- url     : https://prove2.me/submissions/cd1665a5-3cec-46e8-8d3f-ff32825cff0f

import Mathlib
import Definitions.hex_e5.hex_53.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_FriedrichsKernels_Friedrichs
import Definitions.hex_4e.hex_98.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FunctionalCalculusCurve
import Theorems.hex_05.hex_e6.Thm_GlobalTheory_CompanionTheory_WaveCurve_hyp_le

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
theorem _root_.solution (c : ℝ) (N j : ℕ) (t y : ℝ) :
    ‖wv c N j t y‖ ≤ |cut c y * ((1 + y ^ 2) ^ N)⁻¹| * ‖sg(y)‖ ^ j *
      Real.exp (|t| * Real.sqrt (max y 0)) := by
  unfold wv chj
  rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, mul_assoc]
  have := hyp_le j t y
  gcongr
end GlobalTheory.CompanionTheory.WaveCurve
