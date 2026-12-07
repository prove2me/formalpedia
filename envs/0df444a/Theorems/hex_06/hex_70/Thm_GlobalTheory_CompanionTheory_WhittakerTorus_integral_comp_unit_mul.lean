-- Prove2me | Theorems.hex_06.hex_70.Thm_GlobalTheory_CompanionTheory_WhittakerTorus_integral_comp_unit_mul
-- name    : GlobalTheory.CompanionTheory.WhittakerTorus.integral_comp_unit_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:03:23.852787+00:00
-- url     : https://prove2.me/theorems/06707f31-7982-556a-91d9-fcfb75d637e2
-- title:
--   Whittaker Torus: integral comp unit mul
-- statement:
--   The Whittaker Torus construction uses the integral comp unit mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WhittakerWellDefined.lean#L11-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WhittakerWellDefined.lean#L11-L19

import Mathlib
import Definitions.hex_11.hex_40.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_SquareIntegrable_SSmooth
import Definitions.hex_e8.hex_b9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerWellDefined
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WhittakerTorus
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]

theorem GlobalTheory.CompanionTheory.WhittakerTorus.integral_comp_unit_mul (ν : Measure F) [ν.IsAddHaarMeasure] (h : Fˣ) (G : F → ℂ) :
    ∫ y, G ((h : F) * y) ∂ν = ((modulus (h : F) : ℝ) : ℂ)⁻¹ * ∫ t, G t ∂ν := by sorry
