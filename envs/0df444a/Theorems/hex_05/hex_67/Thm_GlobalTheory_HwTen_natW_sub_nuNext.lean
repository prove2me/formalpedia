-- Prove2me | Theorems.hex_05.hex_67.Thm_GlobalTheory_HwTen_natW_sub_nuNext
-- name    : GlobalTheory.HwTen.natW_sub_nuNext
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T07:45:22.52748+00:00
-- url     : https://prove2.me/theorems/0567dfd2-535a-5042-920e-c4739325c7e7
-- title:
--   Hw Ten: nat W sub nu Next
-- statement:
--   The Hw Ten construction uses the nat W sub nu Next property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LeadingMinorsWeightVectorEqTensorExtremalVectors.lean#L20-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LeadingMinorsWeightVectorEqTensorExtremalVectors.lean#L20-L33

import Mathlib
import Definitions.hex_b5.hex_39.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MeasurePreservingMulRight
import Definitions.hex_b0.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqBotOrTopOfTensor
import Definitions.hex_f4.hex_71.Def_Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_FiniteIntertwining
import Definitions.hex_c9.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LeadingMinorsWeightVectorEqTensorExtremalVectors
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.BasicNotions Formalism.L2.DIV GlobalTheory.IndefiniteRowSideFullHecke.MinorOrderedEntries
noncomputable section
open GlobalTheory GlobalTheory.HwTen

theorem GlobalTheory.HwTen.natW_sub_nuNext {n : ℕ} (mu : DomWeight n) (s : Fin n) :
    mu.natW s - Formalism.GradedWeylDivisibility.nuNext mu.natW s =
      if h : s.val + 1 < n then (mu.w s - mu.w ⟨s.val + 1, h⟩).toNat else 0 := by sorry
