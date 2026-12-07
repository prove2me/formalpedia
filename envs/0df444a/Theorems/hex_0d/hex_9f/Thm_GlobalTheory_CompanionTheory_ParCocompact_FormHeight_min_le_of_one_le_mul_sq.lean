-- Prove2me | Theorems.hex_0d.hex_9f.Thm_GlobalTheory_CompanionTheory_ParCocompact_FormHeight_min_le_of_one_le_mul_sq
-- name    : GlobalTheory.CompanionTheory.ParCocompact.FormHeight.min_le_of_one_le_mul_sq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T10:34:08.694608+00:00
-- url     : https://prove2.me/theorems/0d9f669b-c1c9-5877-b82a-6737d12db034
-- title:
--   Form Height: min le of one le mul sq
-- statement:
--   The Form Height construction uses the min le of one le mul sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IdeleBoundOfJointAnisotropic.lean#L109-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IdeleBoundOfJointAnisotropic.lean#L109-L119

import Mathlib
import Definitions.hex_3e.hex_3d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnipMinSubsetMinParOne
import Definitions.hex_0c.hex_12.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CvecSurjective
import Definitions.hex_8d.hex_c0.Def_GroundTheory_AutomorphicForms_AnisotropicUnitaryHeight
import Definitions.hex_3a.hex_da.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IdeleBoundOfJointAnisotropic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxSynthPendingDepth 1
noncomputable section
open NumberField MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet PositivityTheory.ThKR GlobalTheory.CompanionTheory.RedCov GlobalTheory.CompanionTheory.ParCocompact
open Formalism.UG (cT)
open scoped TensorProduct NNReal ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ParCocompact GlobalTheory.CompanionTheory.ParCocompact.FormHeight
open GroundTheory.Automorphic GroundTheory.Automorphic.Anisotropic

theorem GlobalTheory.CompanionTheory.ParCocompact.FormHeight.min_le_of_one_le_mul_sq {D t : ℝ} (hD : 0 < D) (ht : 0 ≤ t) (h : 1 ≤ D * t ^ 2) :
    min 1 D⁻¹ ≤ t := by sorry
