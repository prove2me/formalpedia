-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PowerKernel.dens_integrableOn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:39:07.3144+00:00
-- url     : https://prove2.me/submissions/3439f246-d72a-4b12-aa57-4a2020a25f20

import Mathlib
import Definitions.hex_f7.hex_2f.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealGammaLimits_UnipotentTateFunctionalEquation
import Definitions.hex_d3.hex_48.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealGammaLimits_FunctionalEquationGL2GL1Complex
import Definitions.hex_d8.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ValMeasurableEmbedding
import Definitions.hex_a9.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AbsIntegralTranslatesBound
import Definitions.hex_d0.hex_1c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrablePhi
import Definitions.hex_90.hex_9f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MultIntegralPowerBound
import Theorems.hex_24.hex_0a.Thm_GlobalTheory_CompanionTheory_PowerKernel_measurable_dens
import Theorems.hex_c4.hex_2c.Thm_GlobalTheory_CompanionTheory_PowerKernel_dens_nonneg
import Theorems.hex_aa.hex_9e.Thm_GlobalTheory_CompanionTheory_PowerKernel_dens_le_small
import Theorems.hex_b5.hex_eb.Thm_GlobalTheory_CompanionTheory_PowerKernel_dens_le_large

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PowerKernel
namespace GlobalTheory.CompanionTheory.PowerKernel
theorem _root_.solution {σ : ℝ} (h0 : 0 < σ) (h1 : σ < 1) {N : ℕ} (hN : 1 ≤ N) :
    IntegrableOn (dens σ N) (Ioi 0) := by
  have hA : IntegrableOn (dens σ N) (Ioc 0 1) := by
    have hi : IntegrableOn (fun y : ℝ => y ^ (σ - 1)) (Ioc 0 1) := by
      have := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) (r := σ - 1) (by linarith)
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1 this
    refine Integrable.mono' hi (measurable_dens σ N).aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall fun y hy => ?_)
    rw [Real.norm_of_nonneg (dens_nonneg σ N y)]
    exact dens_le_small σ hN hy.1
  have hB : IntegrableOn (dens σ N) (Ioi 1) := by
    have hi : IntegrableOn (fun y : ℝ => y ^ (σ - 2)) (Ioi 1) :=
      integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
    refine Integrable.mono' hi (measurable_dens σ N).aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun y hy => ?_)
    rw [Real.norm_of_nonneg (dens_nonneg σ N y)]
    exact dens_le_large σ N (lt_trans zero_lt_one hy)
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one' ℝ)]
  exact hA.union hB
end GlobalTheory.CompanionTheory.PowerKernel
