-- Prove2me | Theorems.hex_1c.hex_29.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_KleimanNefF_eq_intNum_7ac0ee8d689c
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_KleimanNefF_eq_intNum_7ac0ee8d689c
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T15:14:51.07152+00:00
-- url     : https://prove2.me/theorems/1c29c01d-54af-58ca-9ebf-d5fe41b333d6
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Kleiman Nef F eq int Num 7ac0ee8d689c: P2 M Ground Theory Heights  Heights Hilbert Samuel Kleiman Nef F eq int Num 7ac0ee8d689c
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Kleiman Nef F eq int Num 7ac0ee8d689c construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Kleiman Nef F eq int Num 7ac0ee8d689c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PKleimanNefF.lean#L51-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PKleimanNefF.lean#L51-L79

import Mathlib
import Definitions.hex_20.hex_25.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsGeneratedProductNonneg
import Definitions.hex_4b.hex_14.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PNefProductNonneg
import Definitions.hex_76.hex_94.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_Assembly
import Definitions.hex_87.hex_28.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_PCutRegular
import Definitions.hex_54.hex_d8.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PVocabMultiHomog
import Definitions.hex_61.hex_0e.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PVocabMultiHomogIdeal
import Definitions.hex_0c.hex_6b.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PVocabDivCycle
import Definitions.hex_7d.hex_0b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_KleimanNefness_KleimanSt
import Definitions.hex_3e.hex_4b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PKleimanNefF
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.KleimanNefF
variable {F : Type} [Field F] {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_KleimanNefF_eq_intNum_7ac0ee8d689c [DecidableEq K] {I : IFamily F ι} (hI : IsFieldIntersection I) :
    ∀ (n : ℕ) (V : Ideal (MRingOver F ι)) (L : Fin n → K → ℤ), IsProjVarF V n →
      I V n L = NumbersDVR.intNum F V L := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«KleimanNefF».«eq_intNum» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_KleimanNefF_eq_intNum_7ac0ee8d689c
