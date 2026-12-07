-- Prove2me | Theorems.hex_0c.hex_23.Thm_GlobalTheory_CompanionTheory_PerUInt_Outer_integrable_rpow_abs_mul_phi
-- name    : GlobalTheory.CompanionTheory.PerUInt.Outer.integrable_rpow_abs_mul_phi
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:35:51.038039+00:00
-- url     : https://prove2.me/theorems/0c23f64a-5b49-54a1-8762-79c3273e57d9
-- title:
--   Outer: integrable rpow abs mul phi
-- statement:
--   The Outer construction uses the integrable rpow abs mul phi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegrableRadialCutoffWeight.lean#L14-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegrableRadialCutoffWeight.lean#L14-L51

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

theorem GlobalTheory.CompanionTheory.PerUInt.Outer.integrable_rpow_abs_mul_phi (τ : ℝ) (hτ : 0 ≤ τ) (h1 : τ < 1) :
    Integrable (fun x : ℝ => |x| ^ (-τ) * phi x) := by sorry
