-- Prove2me | Theorems.hex_3f.hex_69.Thm_GlobalTheory_CompanionTheory_RankinKernel_Jint_symm
-- name    : GlobalTheory.CompanionTheory.RankinKernel.Jint_symm
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:16:14.685597+00:00
-- url     : https://prove2.me/theorems/3f6975f4-f1db-5c35-a569-0823e7113891
-- title:
--   Rankin Kernel: Jint symm
-- statement:
--   The Rankin Kernel construction uses the Jint symm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RankinSelbergLocalFourth.lean#L201-L210
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RankinSelbergLocalFourth.lean#L201-L210

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_1e.hex_69.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankinSelbergLocalFourth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField Ad3 Ad3.R
open scoped ValuativeRel ENNReal
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RankinKernel
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
variable [MeasurableSpace F] [BorelSpace F]

theorem GlobalTheory.CompanionTheory.RankinKernel.Jint_symm (μ : Measure F) [μ.IsAddHaarMeasure] (a : ℝ) (n : ℤ) (u₁ u₃ : F) :
    Jint μ a n u₁ u₃ = Jint μ a n u₃ u₁ := by sorry
