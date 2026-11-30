-- Prove2me | Theorems.hex_3d.hex_8d.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_KleimanNefF_isProjVarF_of_mem_support_c43409ce850c
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_KleimanNefF_isProjVarF_of_mem_support_c43409ce850c
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T15:14:49.701468+00:00
-- url     : https://prove2.me/theorems/3d8d6ed6-5daa-57fb-9f86-c1c808a62cbd
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Kleiman Nef F is Proj Var F of mem support c43409ce850c: P2 M Ground Theory Heights  Heights Hilbert Samuel Kleiman Nef F is Proj Var F of mem suppor
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Kleiman Nef F is Proj Var F of mem support c43409ce850c construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Kleiman Nef F is Proj Var F of mem support c43409ce850c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PKleimanNefF.lean#L26-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PKleimanNefF.lean#L26-L49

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_KleimanNefF_isProjVarF_of_mem_support_c43409ce850c [DecidableEq K] {V : Ideal (MRingOver F ι)} {n : ℕ}
    (hV : IsProjVarF V (n + 1)) {f g : MRingOver F ι} {bf bg : K → ℕ}
    (hf : NumbersDVR.IsMultiHomog f bf) (hg : NumbersDVR.IsMultiHomog g bg) (hfV : f ∉ V) (hgV : g ∉ V)
    {W : Ideal (MRingOver F ι)} (hW : W ∈ (ReciprocityTheory.ChartRestriction.G.AI.I1.ratDiv V f g).support) :
    IsProjVarF W n := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«KleimanNefF».«isProjVarF_of_mem_support» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_KleimanNefF_isProjVarF_of_mem_support_c43409ce850c
