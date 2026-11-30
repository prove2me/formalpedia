-- Prove2me | Theorems.hex_07.hex_0c.Thm_GlobalTheory_DimPartsTest_recMatching_eCoef
-- name    : GlobalTheory.DimPartsTest.recMatching_eCoef
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T22:54:18.926481+00:00
-- url     : https://prove2.me/theorems/070c85bd-c721-52ff-933c-54e9de8f9225
-- title:
--   Dim Parts Test: rec Matching e Coef
-- statement:
--   The Dim Parts Test construction uses the rec Matching e Coef property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/RotationExamples/DimPartsOfGoodIdempotentZero.lean#L87-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/RotationExamples/DimPartsOfGoodIdempotentZero.lean#L87-L87

import Mathlib
import Definitions.hex_f5.hex_05.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_LinearCoefficientData
import Definitions.hex_ca.hex_81.Def_Development_AbelianVarietyTheory_Counterexamples_RotationExamples_DimPartsOfGoodIdempotentZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Formalism.L2.Theta
open Formalism.IndefR Formalism.L2.DIV GlobalTheory.IndefiniteRowSideFullHecke.LinearCoefficientData
open scoped TensorProduct
open GlobalTheory GlobalTheory.DimPartsTest
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}

theorem GlobalTheory.DimPartsTest.recMatching_eCoef {Pg : Finset (Pl D.host.E)} (h : IsRecPlaces D Pg) : (recMatching h).eCoef = eCoef h := by sorry
