-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.InvGammaStrip.exists_bound_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T11:39:12.923871+00:00
-- url     : https://prove2.me/submissions/79933b52-9efd-4a38-9e7e-44d5f4462e37

import Mathlib
import Definitions.hex_b0.hex_61.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ExplicitFormula_LGrowthGamma
import Definitions.hex_f1.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_DigammaBoundVerticalStrip
import Definitions.hex_c2.hex_0d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormInvGammaLeReflect
import Theorems.hex_9f.hex_36.Thm_GlobalTheory_CompanionTheory_InvGammaStrip_norm_inv_Gamma_le_reflect

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Complex Set
open scoped Real
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.InvGammaStrip
namespace GlobalTheory.CompanionTheory.InvGammaStrip
theorem _root_.solution (a : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ z : ℂ, a ≤ z.re → z.re ≤ 1 / 2 → z.im ≠ 0 →
      ‖(Complex.Gamma z)⁻¹‖ ≤ K * Real.exp (π * |z.im|) := by
  have hc : ContinuousOn Real.Gamma (Icc (1 / 2) (max (1 / 2) (1 - a))) := fun x hx =>
    (Real.differentiableAt_Gamma fun m h => by
      have h0 := hx.1
      have h1 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      rw [h] at h0
      linarith).continuousAt.continuousWithinAt
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  refine ⟨|M| / π, by positivity, fun z h1 h2 h3 => ?_⟩
  refine (norm_inv_Gamma_le_reflect (by linarith) h3).trans ?_
  have hb : Real.Gamma (1 - z.re) ≤ |M| := by
    have := hM (1 - z.re) ⟨by linarith, le_max_of_le_right (by linarith)⟩
    exact (le_abs_self _).trans (this.trans (le_abs_self _))
  rw [div_mul_eq_mul_div]
  gcongr
end GlobalTheory.CompanionTheory.InvGammaStrip
