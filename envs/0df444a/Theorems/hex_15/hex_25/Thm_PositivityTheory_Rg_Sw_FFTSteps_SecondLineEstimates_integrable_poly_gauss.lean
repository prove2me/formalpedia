-- Prove2me | Theorems.hex_15.hex_25.Thm_PositivityTheory_Rg_Sw_FFTSteps_SecondLineEstimates_integrable_poly_gauss
-- name    : PositivityTheory.Rg.Sw.FFTSteps.SecondLineEstimates.integrable_poly_gauss
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T05:19:25.875666+00:00
-- url     : https://prove2.me/theorems/152599e6-e4d2-56f2-a559-ba4f6b2cb318
-- title:
--   Second Line Estimates: integrable poly gauss
-- statement:
--   The Second Line Estimates construction uses the integrable poly gauss property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GaussianPlaneIntegrals/SecLineA.lean#L51-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GaussianPlaneIntegrals/SecLineA.lean#L51-L77

import Definitions.hex_c4.hex_dd.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GaussianPlaneIntegrals_AssemblyAlt
import Definitions.hex_9c.hex_62.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_SchwartzBilinear_OneAddPowMulExpLe
import Definitions.hex_c9.hex_3b.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GaussianPlaneIntegrals_SecLineA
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
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.FFTSteps PositivityTheory.Rg.Sw.FFTSteps.SecondLineEstimates
variable {m n : ℕ}

theorem PositivityTheory.Rg.Sw.FFTSteps.SecondLineEstimates.integrable_poly_gauss (N : ℕ) {β : ℝ} (hβ : 0 < β) :
    Integrable (fun x : Fin m → Fin n → ℂ => (1 + sq x) ^ N * Real.exp (-β * sq x)) := by sorry
