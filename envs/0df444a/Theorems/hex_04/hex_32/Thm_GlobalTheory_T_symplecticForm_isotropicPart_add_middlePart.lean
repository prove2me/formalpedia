-- Prove2me | Theorems.hex_04.hex_32.Thm_GlobalTheory_T_symplecticForm_isotropicPart_add_middlePart
-- name    : GlobalTheory.T.symplecticForm_isotropicPart_add_middlePart
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T12:24:09.687639+00:00
-- url     : https://prove2.me/theorems/04329750-0a20-53cd-91b7-00e2ec8374a9
-- title:
--   T: symplectic Form isotropic Part add middle Part
-- statement:
--   The T construction uses the symplectic Form isotropic Part add middle Part property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SymplecticFormIsotropicPartAddMiddlePartStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SymplecticFormIsotropicPartAddMiddlePartStatement.lean#L9-L10

import Mathlib
import Definitions.hex_6e.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SymplecticFormIsotropicPartAddMiddlePart
import Definitions.hex_58.hex_3b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_AdjointIsotropicDecomposition
import Definitions.hex_58.hex_18.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SymplecticFormIsotropicPartAddMiddlePartStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory NumberField Matrix
open GlobalTheory.IndefiniteRowSideFullHecke.AdjointIsotropicDecomposition
open scoped ContDiff
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.symplecticForm_isotropicPart_add_middlePart : ∀ (D : D7) (V V' W : HSp D) (r : ℕ) (C : Matrix (Fin V.rank) (Fin r) D.host.E) (B : Matrix (Fin V.rank) (Fin V'.rank) D.host.E), IsIsoSplit V V' C B → ∀ (y y' : Mx D W.rank r) (x x' : WO V' W), symplOH V W (isoPart V W C y + midPart V V' W B x) (isoPart V W C y' + midPart V V' W B x') = symplOH V' W x x' := by sorry
