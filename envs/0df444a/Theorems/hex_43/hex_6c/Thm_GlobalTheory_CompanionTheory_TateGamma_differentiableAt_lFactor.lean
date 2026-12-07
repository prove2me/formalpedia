-- Prove2me | Theorems.hex_43.hex_6c.Thm_GlobalTheory_CompanionTheory_TateGamma_differentiableAt_lFactor
-- name    : GlobalTheory.CompanionTheory.TateGamma.differentiableAt_lFactor
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:16:34.937985+00:00
-- url     : https://prove2.me/theorems/436c6a46-4412-5c67-8a8b-db03b33006f1
-- title:
--   Tate Gamma: differentiable At l Factor
-- statement:
--   The Tate Gamma construction uses the differentiable At l Factor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RankinSelbergGammaFactor.lean#L23-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RankinSelbergGammaFactor.lean#L23-L37

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_48.hex_26.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankinSelbergGammaFactor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory.LocalField
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TateGamma
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

theorem GlobalTheory.CompanionTheory.TateGamma.differentiableAt_lFactor {c : Fˣ →* ℂˣ} (hc : Ad3.IsUnit1 c) {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ (localLFactor c) s := by sorry
