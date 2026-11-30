-- Prove2me | Theorems.hex_3e.hex_3a.Thm_GlobalTheory_CompanionTheory_Ar_Flat_fcNorm_arith
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.fcNorm_arith
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T10:03:57.182342+00:00
-- url     : https://prove2.me/theorems/3e3a6327-e3af-4b52-8fd9-8a4545836c3a
-- title:
--   Flat: fc Norm arith
-- statement:
--   The Flat construction uses the fc Norm arith property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/RiemannFormPeriodDeterminantBound.lean#L16-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/RiemannFormPeriodDeterminantBound.lean#L16-L23

import Mathlib
import Definitions.hex_50.hex_01.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FcIndepDetNeZeroOfRank
import Definitions.hex_d6.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RiemannFormPeriodDeterminantBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped ComplexOrder
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat

theorem GlobalTheory.CompanionTheory.Ar.Flat.fcNorm_arith {ne nw ns h₁ h₂ t u : ℝ} (hh₂ : 0 < h₂) (ht : 0 < t)
    (hnw : nw * h₂ = t) (hmain : ne * ne * h₂ * h₁ = t * u * ns) :
    (ne / nw) ^ 2 * h₁ = u * t⁻¹ * ns * h₂ := by sorry
