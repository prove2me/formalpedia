-- Prove2me | Theorems.hex_3e.hex_c3.Thm_GlobalTheory_CompanionTheory_ConvTest_integrable_reflect
-- name    : GlobalTheory.CompanionTheory.ConvTest.integrable_reflect
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-24T11:32:47.6778+00:00
-- url     : https://prove2.me/theorems/3ec39e7e-6a1f-49e1-8727-24481f0903bd
-- title:
--   Conv Test: integrable reflect
-- statement:
--   The Conv Test construction uses the integrable reflect property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegrableReflect.lean#L44-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegrableReflect.lean#L44-L50

import Mathlib
import Definitions.hex_73.hex_8e.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaCellCovers_KernelL2RowsColumns
import Definitions.hex_99.hex_96.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableReflect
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
open scoped Pointwise
open PositivityTheory.Rg.BcB.E1
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ConvTest
variable (X : Ctx)

theorem GlobalTheory.CompanionTheory.ConvTest.integrable_reflect {ψ : X.G → ℂ} (hψ : Tst ψ) (y : X.G) :
    Integrable (fun z => ‖ψ (z⁻¹ * y)‖) X.μ := by sorry
