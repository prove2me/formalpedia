-- Prove2me | Theorems.hex_2e.hex_cb.Thm_GlobalTheory_CompanionTheory_PowerKernel_kernel_scale
-- name    : GlobalTheory.CompanionTheory.PowerKernel.kernel_scale
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:35:46.233566+00:00
-- url     : https://prove2.me/theorems/2ecbeb0e-1181-55a6-b993-668a6f677010
-- title:
--   Power Kernel: kernel scale
-- statement:
--   The Power Kernel construction uses the kernel scale property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MultIntegralPowerBound.lean#L99-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MultIntegralPowerBound.lean#L99-L109

import Mathlib
import Definitions.hex_f7.hex_2f.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealGammaLimits_UnipotentTateFunctionalEquation
import Definitions.hex_d3.hex_48.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealGammaLimits_FunctionalEquationGL2GL1Complex
import Definitions.hex_d8.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ValMeasurableEmbedding
import Definitions.hex_a9.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AbsIntegralTranslatesBound
import Definitions.hex_d0.hex_1c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrablePhi
import Definitions.hex_90.hex_9f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MultIntegralPowerBound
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

theorem GlobalTheory.CompanionTheory.PowerKernel.kernel_scale (σ : ℝ) (N : ℕ) {q : ℝ} (hq : 0 < q) (t : ℝˣ) :
    |((t * Units.mk0 q hq.ne' : ℝˣ) : ℝ)| ^ (σ - 1) /
        (1 + |((t * Units.mk0 q hq.ne' : ℝˣ) : ℝ)⁻¹| * q) ^ N =
      q ^ (σ - 1) * (|(t : ℝ)| ^ (σ - 1) / (1 + |(t : ℝ)⁻¹| * 1) ^ N) := by sorry
