-- Prove2me | Theorems.hex_39.hex_de.Thm_GlobalTheory_RowReal_WeightsX_length_psiPar
-- name    : GlobalTheory.RowReal.WeightsX.length_psiPar
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T07:45:00.695009+00:00
-- url     : https://prove2.me/theorems/39de15ab-c734-521b-a476-4568d20d6386
-- title:
--   Weights X: length psi Par
-- statement:
--   The Weights X construction uses the length psi Par property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ChiGridHighestWeightEqCompactChainParameter.lean#L104-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ChiGridHighestWeightEqCompactChainParameter.lean#L104-L105

import Mathlib
import Definitions.hex_b5.hex_39.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MeasurePreservingMulRight
import Definitions.hex_b0.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqBotOrTopOfTensor
import Definitions.hex_f4.hex_71.Def_Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_FiniteIntertwining
import Definitions.hex_a2.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ChiGridHighestWeightEqCompactChainParameter
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.BasicNotions Formalism.L2.DIV GlobalTheory.IndefiniteRowSideFullHecke.MinorOrderedEntries GlobalTheory.ChiGrid GlobalTheory.RowReal
open Formalism.BasicNotions.TH Formalism.L2.Theta
open GlobalTheory GlobalTheory.RowReal GlobalTheory.RowReal.WeightsX
open GlobalTheory.SignedHC

theorem GlobalTheory.RowReal.WeightsX.length_psiPar (D : D7) (C : ℝ) (τ : D.what₂.Tau) : (rowEntries D C τ).psiPar.length = rankP D D.R.m := by sorry
