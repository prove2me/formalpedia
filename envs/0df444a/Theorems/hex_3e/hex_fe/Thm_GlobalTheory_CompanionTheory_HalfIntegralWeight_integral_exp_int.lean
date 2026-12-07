-- Prove2me | Theorems.hex_3e.hex_fe.Thm_GlobalTheory_CompanionTheory_HalfIntegralWeight_integral_exp_int
-- name    : GlobalTheory.CompanionTheory.HalfIntegralWeight.integral_exp_int
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:01:49.957464+00:00
-- url     : https://prove2.me/theorems/3efef0ac-5942-5100-a1ab-a390af9f8313
-- title:
--   Half Integral Weight: integral exp int
-- statement:
--   The Half Integral Weight construction uses the integral exp int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnfoldingOfBound.lean#L27-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnfoldingOfBound.lean#L27-L29

import Mathlib
import Definitions.hex_b2.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_FaceMapCompSuccAboveCastSucc
import Definitions.hex_07.hex_f0.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsTailBis
import Definitions.hex_1a.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnfoldingOfBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Ad3 Ad3.S
open MeasureTheory Complex Filter Topology
open scoped ComplexConjugate Real
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HalfIntegralWeight

theorem GlobalTheory.CompanionTheory.HalfIntegralWeight.integral_exp_int (j : ℤ) :
    ∫ x : ℝ in (0 : ℝ)..1, cexp (2 * π * I * j * x) = if j = 0 then 1 else 0 := by sorry
