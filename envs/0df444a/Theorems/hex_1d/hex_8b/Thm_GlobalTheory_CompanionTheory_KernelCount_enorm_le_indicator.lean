-- Prove2me | Theorems.hex_1d.hex_8b.Thm_GlobalTheory_CompanionTheory_KernelCount_enorm_le_indicator
-- name    : GlobalTheory.CompanionTheory.KernelCount.enorm_le_indicator
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-24T11:50:37.58102+00:00
-- url     : https://prove2.me/theorems/1d8bb3df-9ed1-4617-bfcb-208af91a6534
-- title:
--   Kernel Count: enorm le indicator
-- statement:
--   The Kernel Count construction uses the enorm le indicator property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CntBasicOfKerBasic.lean#L48-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CntBasicOfKerBasic.lean#L48-L55

import Mathlib
import Definitions.hex_73.hex_8e.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaCellCovers_KernelL2RowsColumns
import Definitions.hex_26.hex_02.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CntBasicOfKerBasic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped ENNReal Pointwise
open PositivityTheory.Rg.BcB.E1
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.KernelCount

theorem GlobalTheory.CompanionTheory.KernelCount.enorm_le_indicator {G : Type} [TopologicalSpace G] (φ : G → ℂ) (B : ℝ)
    (hB : ∀ z, ‖φ z‖ ≤ B) (z : G) :
    ‖φ z‖ₑ ≤ ENNReal.ofReal B * (tsupport φ).indicator (1 : G → ℝ≥0∞) z := by sorry
