-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PerUInt.Outer.rpow_anti
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T14:36:45.917896+00:00
-- url     : https://prove2.me/submissions/17bc4701-315a-41ef-8c6c-acfc8f6036be

import Mathlib
import Definitions.hex_f7.hex_2f.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealGammaLimits_UnipotentTateFunctionalEquation
import Definitions.hex_d3.hex_48.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealGammaLimits_FunctionalEquationGL2GL1Complex
import Definitions.hex_d8.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ValMeasurableEmbedding
import Definitions.hex_a9.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AbsIntegralTranslatesBound
import Definitions.hex_d0.hex_1c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrablePhi
import Definitions.hex_77.hex_77.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableRadialCutoffWeight

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PerUInt GlobalTheory.CompanionTheory.PerUInt.Outer
namespace GlobalTheory.CompanionTheory.PerUInt.Outer
theorem _root_.solution {x y r : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hr : r ≤ 0) : y ^ r ≤ x ^ r :=
  Real.antitoneOn_rpow_Ioi_of_exponent_nonpos hr (mem_Ioi.2 hx) (mem_Ioi.2 (hx.trans_le hxy)) hxy
end GlobalTheory.CompanionTheory.PerUInt.Outer
