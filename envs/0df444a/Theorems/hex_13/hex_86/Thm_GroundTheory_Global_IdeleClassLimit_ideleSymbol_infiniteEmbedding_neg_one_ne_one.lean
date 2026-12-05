-- Prove2me | Theorems.hex_13.hex_86.Thm_GroundTheory_Global_IdeleClassLimit_ideleSymbol_infiniteEmbedding_neg_one_ne_one
-- name    : GroundTheory.Global.IdeleClassLimit.ideleSymbol_infiniteEmbedding_neg_one_ne_one
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T11:47:34.014411+00:00
-- url     : https://prove2.me/theorems/13864ff6-0d56-5d67-84d8-afe07039bd79
-- title:
--   Idele Class Limit: idele Symbol infinite Embedding neg one ne one
-- statement:
--   The Idele Class Limit construction uses the idele Symbol infinite Embedding neg one ne one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/GlobalReciprocity/RealPlaces.lean#L194-L206
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/GlobalReciprocity/RealPlaces.lean#L194-L206

import Mathlib
import Definitions.hex_82.hex_7c.Def_GroundTheory_GlobalFields_GlobalReciprocity_NormSquare
import Definitions.hex_0c.hex_b8.Def_GroundTheory_GlobalFields_GlobalReciprocity_RealPlacesQuadratic
import Definitions.hex_aa.hex_d7.Def_GroundTheory_GlobalFields_NormResidueSymbol_Functorial
import Definitions.hex_b4.hex_58.Def_GroundTheory_GlobalFields_GlobalReciprocity_RealPlaces
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open NumberField NumberField.InfinitePlace NumberField.InfinitePlace.Completion IntermediateField
  GroundTheory.LocalField.Abstract IdeleGroup
open scoped GroundTheory.LocalField.Abstract ComplexConjugate NumberField.LiesOver
local notation "ℚ̄" => AlgebraicClosure ℚ
noncomputable section
open GroundTheory.Global.IdeleClassLimit
open FiniteSubfield
variable {K E : FiniteSubfield} [Fact (K ≤ E)] (τ : E.1 ≃ₐ[K.1] E.1)
variable {τ} (hτ : τ * τ = 1) {i : E.1} (hi : i * i = -1) (hτi : τ i = -i)
include hτ hi hτi

theorem GroundTheory.Global.IdeleClassLimit.ideleSymbol_infiniteEmbedding_neg_one_ne_one
    [(E.1.fixingSubgroup.subgroupOf (fixedSubfield τ).1.fixingSubgroup).Normal]
    [IsMulCommutative (E.1 ≃ₐ[(fixedSubfield τ).1] E.1)] {w : InfinitePlace E.1}
    (hτw : ComplexEmbedding.IsConj w.embedding τ) :
    ideleSymbol (fixedSubfield τ).1 E.1
      (infiniteEmbedding (w.comap (algebraMap (fixedSubfield τ).1 E.1)) (-1)) ≠ 1 := by sorry
