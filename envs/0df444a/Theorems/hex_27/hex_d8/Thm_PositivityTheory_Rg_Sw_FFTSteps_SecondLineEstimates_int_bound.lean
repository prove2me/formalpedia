-- Prove2me | Theorems.hex_27.hex_d8.Thm_PositivityTheory_Rg_Sw_FFTSteps_SecondLineEstimates_int_bound
-- name    : PositivityTheory.Rg.Sw.FFTSteps.SecondLineEstimates.int_bound
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T05:20:27.768213+00:00
-- url     : https://prove2.me/theorems/27d8fea9-7bdd-43fd-8b6c-373e07be67c1
-- title:
--   Second Line Estimates: int bound
-- statement:
--   The Second Line Estimates construction uses the int bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GaussianPlaneIntegrals/SecLine.lean#L84-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GaussianPlaneIntegrals/SecLine.lean#L84-L97

import Definitions.hex_5e.hex_3f.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GaussianPlaneIntegrals_SecLineB
import Definitions.hex_ba.hex_47.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GaussianPlaneIntegrals_SecLine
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

theorem PositivityTheory.Rg.Sw.FFTSteps.SecondLineEstimates.int_bound (hb : b.IsHermitian) (hc : 0 < c) (Cp : ℝ) (hCp : 0 ≤ Cp) (D : ℕ)
    (hP : ∀ x, ‖evX P x‖ ≤ Cp * (1 + sq x) ^ D) (k : ℕ) (z : ℂ) (hz : |z.im| ≤ dl c t b)
    (x : Fin m → Fin n → ℂ) :
    ‖hk ε c t P b k x * Complex.exp (Complex.I * t * z * (b * gramX ε x).trace)‖ ≤
      Cp * (|t| * kb b) ^ k * ((1 + sq x) ^ (D + k) * Real.exp (-(3 * c / 4) * sq x)) := by sorry
