-- Prove2me | Theorems.hex_0b.hex_95.Thm_GlobalTheory_CompanionTheory_RankinKernel_ePow_of_ne
-- name    : GlobalTheory.CompanionTheory.RankinKernel.ePow_of_ne
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:10:57.789979+00:00
-- url     : https://prove2.me/theorems/0b952a20-f361-508a-b8d8-3a0ff28c13ec
-- title:
--   Rankin Kernel: e Pow of ne
-- statement:
--   The Rankin Kernel construction uses the e Pow of ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RankinSelbergLocalFourth.lean#L19-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RankinSelbergLocalFourth.lean#L19-L20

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

theorem GlobalTheory.CompanionTheory.RankinKernel.ePow_of_ne (a : ℝ) {t : F} (ht : t ≠ 0) :
    ePow a t = ENNReal.ofReal ((modulus t : ℝ) ^ a) := by sorry
