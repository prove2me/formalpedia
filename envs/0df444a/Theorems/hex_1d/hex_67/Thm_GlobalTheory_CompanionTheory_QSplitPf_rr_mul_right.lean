-- Prove2me | Theorems.hex_1d.hex_67.Thm_GlobalTheory_CompanionTheory_QSplitPf_rr_mul_right
-- name    : GlobalTheory.CompanionTheory.QSplitPf.rr_mul_right
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T18:38:17.008485+00:00
-- url     : https://prove2.me/theorems/1d67e43b-d870-56e8-8af1-65dc6e114908
-- title:
--   QSplit Pf: rr mul right
-- statement:
--   The QSplit Pf construction uses the rr mul right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsLocallyConstantOfRightInv.lean#L147-L151
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsLocallyConstantOfRightInv.lean#L147-L151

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

theorem GlobalTheory.CompanionTheory.QSplitPf.rr_mul_right (Γ' K : Subgroup B) {k : B} (hk : k ∈ K) (y : B) : rr Γ' K (y * k) = rr Γ' K y := by sorry
