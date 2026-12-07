-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WhittakerGL2Bound.sF_x_decay
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:04:39.154502+00:00
-- url     : https://prove2.me/submissions/d3855d65-9b10-4453-8ac8-ccc474082e1e

import Mathlib
import Definitions.hex_ae.hex_88.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocallyConstantMajorants_GammaSplitting_UnipotentTateFunctionalEquation
import Definitions.hex_77.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableMulCIff
import Definitions.hex_f8.hex_16.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PartialFourierBoundSeminorm
import Definitions.hex_df.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SeminormCompUnitaryLe
import Definitions.hex_97.hex_12.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormWhittakerGL2LeIntegral
import Definitions.hex_5b.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralDecayProductLeRatioPow
import Definitions.hex_bf.hex_98.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Gl2ComplexIwasawaDecomposition
import Definitions.hex_38.hex_67.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AbsoluteBoundComplex
import Definitions.hex_d3.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerGL2BoundComplex
import Theorems.hex_60.hex_d0.Thm_GlobalTheory_CompanionTheory_WhittakerGL2Bound_schw_pow
import Theorems.hex_e4.hex_39.Thm_GlobalTheory_CompanionTheory_GodementFE_dd_sq_int
import Theorems.hex_bb.hex_e2.Thm_GlobalTheory_CompanionTheory_GodementFE_norm_psiC


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Topology
open Ad3.K Ad3.K.LC Ad3.K.LC.C GlobalTheory.CompanionTheory.GodementFE
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WhittakerGL2Bound
open GlobalTheory.CompanionTheory.GodementFE.Unif
namespace GlobalTheory.CompanionTheory.WhittakerGL2Bound
theorem _root_.solution (a : ℕ) : ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧ ∀ (f : Sp) (x ξ : ℂ),
    ‖sF f x ξ‖ ≤ C * pS N f * dd x ^ a := by
  have hJ : 0 ≤ ∫ u : ℂ, dd u ^ 2 := integral_nonneg fun u => by positivity
  refine ⟨2 ^ (2 * a + 4) * ∫ u : ℂ, dd u ^ 2, 2 * a + 4, by positivity, fun f x ξ => ?_⟩
  set K : ℝ := 2 ^ (2 * a + 4) * pS (2 * a + 4) f with hK
  have h1 : ‖sF f x ξ‖ ≤ ∫ u : ℂ, K * dd x ^ a * dd u ^ 2 := by
    refine norm_integral_le_of_norm_le (dd_sq_int.const_mul _)
      (Eventually.of_forall fun u => ?_)
    rw [norm_mul, norm_psiC, mul_one]
    calc ‖f ![x, u]‖ ≤ K * (dd x ^ a * dd u ^ 2) := schw_pow a f x u
      _ = _ := by ring
  rw [integral_const_mul] at h1
  calc _ ≤ _ := h1
    _ = _ := by rw [hK]; ring
end GlobalTheory.CompanionTheory.WhittakerGL2Bound
