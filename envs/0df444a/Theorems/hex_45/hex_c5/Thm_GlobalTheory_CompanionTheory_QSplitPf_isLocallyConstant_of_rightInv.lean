-- Prove2me | Theorems.hex_45.hex_c5.Thm_GlobalTheory_CompanionTheory_QSplitPf_isLocallyConstant_of_rightInv
-- name    : GlobalTheory.CompanionTheory.QSplitPf.isLocallyConstant_of_rightInv
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T18:35:57.749757+00:00
-- url     : https://prove2.me/theorems/45c5f830-0d2d-5e81-8951-a469f90e8a82
-- title:
--   QSplit Pf: is Locally Constant of right Inv
-- statement:
--   The QSplit Pf construction uses the is Locally Constant of right Inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsLocallyConstantOfRightInv.lean#L15-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsLocallyConstantOfRightInv.lean#L15-L28

import Mathlib
import Definitions.hex_93.hex_87.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_LocalComparisonSplitting_GlobalCharacterOfInputs
import Definitions.hex_78.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsLocallyConstantOfRightInv
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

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
variable {B : Type} [Group B] [TopologicalSpace B] [IsTopologicalGroup B]

theorem GlobalTheory.CompanionTheory.QSplitPf.isLocallyConstant_of_rightInv {X : Type} {V : Subgroup B} (hV : IsOpen (V : Set B)) {f : B → X}
    (hf : ∀ v ∈ V, ∀ y, f (y * v) = f y) : IsLocallyConstant f := by sorry
