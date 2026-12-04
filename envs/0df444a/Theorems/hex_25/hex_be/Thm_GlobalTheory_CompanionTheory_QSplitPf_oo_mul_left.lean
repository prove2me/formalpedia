-- Prove2me | Theorems.hex_25.hex_be.Thm_GlobalTheory_CompanionTheory_QSplitPf_oo_mul_left
-- name    : GlobalTheory.CompanionTheory.QSplitPf.oo_mul_left
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T18:37:30.688638+00:00
-- url     : https://prove2.me/theorems/25befb8b-966d-581f-ab17-162c23cfc867
-- title:
--   QSplit Pf: oo mul left
-- statement:
--   The QSplit Pf construction uses the oo mul left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsLocallyConstantOfRightInv.lean#L142-L145
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsLocallyConstantOfRightInv.lean#L142-L145

import Mathlib
import Definitions.hex_93.hex_87.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_LocalComparisonSplitting_GlobalCharacterOfInputs
import Definitions.hex_78.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsLocallyConstantOfRightInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GlobalTheory.BCT PositivityTheory.Rg.BcB.G8
open scoped ENNReal Classical
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.QSplitPf
variable {B : Type} [Group B]

theorem GlobalTheory.CompanionTheory.QSplitPf.oo_mul_left (Γ' K : Subgroup B) {h : B} (hh : h ∈ Γ') (y : B) : oo Γ' K (h * y) = oo Γ' K y := by sorry
