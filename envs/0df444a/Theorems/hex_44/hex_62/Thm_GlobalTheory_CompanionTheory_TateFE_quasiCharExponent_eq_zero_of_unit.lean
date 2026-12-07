-- Prove2me | Theorems.hex_44.hex_62.Thm_GlobalTheory_CompanionTheory_TateFE_quasiCharExponent_eq_zero_of_unit
-- name    : GlobalTheory.CompanionTheory.TateFE.quasiCharExponent_eq_zero_of_unit
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:04:41.818862+00:00
-- url     : https://prove2.me/theorems/4462babe-0096-5a2f-b65f-7d75a00dc6a5
-- title:
--   Tate FE: quasi Char Exponent eq zero of unit
-- statement:
--   The Tate FE construction uses the quasi Char Exponent eq zero of unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WhittakerLocalTateIntegral.lean#L8-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WhittakerLocalTateIntegral.lean#L8-L12

import Mathlib
import Definitions.hex_11.hex_40.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_SquareIntegrable_SSmooth
import Definitions.hex_c5.hex_20.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerLocalTateIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.SchwartzSpaceL2
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TateFE

theorem GlobalTheory.CompanionTheory.TateFE.quasiCharExponent_eq_zero_of_unit {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {χ : Fˣ →* ℂˣ} (hχ : IsUnit1 χ) : quasiCharExponent χ = 0 := by sorry
