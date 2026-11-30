-- Prove2me | solution 1 for Formalism.MainNotions.TwistedPlaces.sum_rowd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T16:57:23.610597+00:00
-- url     : https://prove2.me/submissions/0cc4004e-5d46-4b24-8e9f-ff5470a0b588

import Definitions.hex_48.hex_e9.Def_Formalism_SharpRestriction_LevelLetterCocycles_MemPrimesOverOfMem
import Definitions.hex_cb.hex_e8.Def_Formalism_SharpRestriction_LevelLetterCocycles_NEqRZeroMulXPow
import Theorems.hex_16.hex_b0.Thm_Formalism_MainNotions_TwistedPlaces_hB_le
import Theorems.hex_d3.hex_75.Thm_Formalism_MainNotions_TwistedPlaces_rowd_sum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.TwistedPlaces
open Formalism.BasicNotions Formalism.MainNotions NumberField IsDedekindDomain
variable {D : D7} (L : SizeData₂ D)
variable {C : ℝ} (hC : 0 < C) (P : ParameterChoice' D L) (hPar : ParametersPolynomiallyBounded L C P) (hL : Large L.sc.x L.sc.eps C)
include hC P hPar hL
namespace Formalism.MainNotions.TwistedPlaces
theorem _root_.solution (T : Finset ℕ) (hT : ∀ l ∈ T, 2 ≤ l ∧ Odd l ∧ ordH D l ≤ 4 * D.host.Lw) :
    ∑ l ∈ T, 4 * D.R.f * C * D.R.r * hB L * (Real.log l / (l : ℝ) ^ 2) ≤
      32 * C * D.R.f * D.R.m * L.sc.b * large₂ L ^ 2 := by
  have h := rowd_sum L hC P hPar hL T hT
  have hh := hB_le L hC P hPar hL
  have hf : (0 : ℝ) ≤ D.R.f := by positivity
  rw [← Finset.mul_sum]
  calc 4 * D.R.f * C * D.R.r * hB L * ∑ l ∈ T, Real.log l / (l : ℝ) ^ 2
      = 4 * D.R.f * C * hB L * ((D.R.r : ℝ) * ∑ l ∈ T, Real.log l / (l : ℝ) ^ 2) := by ring
    _ ≤ 4 * D.R.f * C * (2 * L.sc.b) * (4 * D.R.m * large₂ L ^ 2) := by
        have : 0 ≤ (D.R.r : ℝ) * ∑ l ∈ T, Real.log l / (l : ℝ) ^ 2 := by
          apply mul_nonneg (by positivity) (Finset.sum_nonneg (fun l _ => by positivity))
        have : 0 ≤ 4 * (D.R.f : ℝ) * C * (2 * L.sc.b) := by have := one_le_b L; positivity
        gcongr
    _ = 32 * C * D.R.f * D.R.m * L.sc.b * large₂ L ^ 2 := by ring
end Formalism.MainNotions.TwistedPlaces
