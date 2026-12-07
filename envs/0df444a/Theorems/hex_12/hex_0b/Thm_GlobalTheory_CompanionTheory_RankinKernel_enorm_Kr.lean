-- Prove2me | Theorems.hex_12.hex_0b.Thm_GlobalTheory_CompanionTheory_RankinKernel_enorm_Kr
-- name    : GlobalTheory.CompanionTheory.RankinKernel.enorm_Kr
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:15:54.338435+00:00
-- url     : https://prove2.me/theorems/120b0835-b9b8-5e32-8cd1-c0f361128f17
-- title:
--   Rankin Kernel: enorm Kr
-- statement:
--   The Rankin Kernel construction uses the enorm Kr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RankinSelbergLocalFourth.lean#L354-L362
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RankinSelbergLocalFourth.lean#L354-L362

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

theorem GlobalTheory.CompanionTheory.RankinKernel.enorm_Kr {ν c : Fˣ →* ℂˣ} (hν : IsUnit1 ν) (hc : IsUnit1 c) (s : ℂ) (r₁ r₃ : Fin 2 → F) :
    ‖Kr ν c s r₁ ![0, 1] r₃‖ₑ = Kc s.re ((r₁ 0, r₁ 1), (r₃ 0, r₃ 1)) := by sorry
