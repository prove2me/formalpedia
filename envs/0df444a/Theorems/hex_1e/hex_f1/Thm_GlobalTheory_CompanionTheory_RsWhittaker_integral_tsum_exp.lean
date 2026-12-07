-- Prove2me | Theorems.hex_1e.hex_f1.Thm_GlobalTheory_CompanionTheory_RsWhittaker_integral_tsum_exp
-- name    : GlobalTheory.CompanionTheory.RsWhittaker.integral_tsum_exp
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:18:15.252602+00:00
-- url     : https://prove2.me/theorems/1ef1e95e-48f8-593f-b318-03bac11a5fef
-- title:
--   Rs Whittaker: integral tsum exp
-- statement:
--   The Rs Whittaker construction uses the integral tsum exp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NewformLiftWhittakerExpansion.lean#L224-L243
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NewformLiftWhittakerExpansion.lean#L224-L243

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_43.hex_c4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NewformLiftWhittakerExpansion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.GodementSection (localChar adeleAt glAt)
open GroundTheory.Automorphic.GL2Classical
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open scoped NumberField.AdeleRing ValuativeRel ENNReal ComplexConjugate
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RsWhittaker
open Ad3 Ad3.R
local notation "𝔸f" => FiniteAdeleRing (𝓞 ℚ) ℚ

theorem GlobalTheory.CompanionTheory.RsWhittaker.integral_tsum_exp (b : ℕ → ℂ) (hb : Summable fun n => ‖b n‖) (m : ℕ → ℤ) :
    ∫ x in (0 : ℝ)..1, ∑' n, b n * Complex.exp (2 * Real.pi * Complex.I * (m n) * (x : ℝ)) =
      ∑' n, if m n = 0 then b n else 0 := by sorry
