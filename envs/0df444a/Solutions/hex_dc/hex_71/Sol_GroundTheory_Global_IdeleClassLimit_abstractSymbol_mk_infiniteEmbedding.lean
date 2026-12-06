-- Prove2me | solution 1 for GroundTheory.Global.IdeleClassLimit.abstractSymbol_mk_infiniteEmbedding
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T20:42:45.715171+00:00
-- url     : https://prove2.me/submissions/f86f4af2-9203-4eac-b201-cb22d25d72fe

import Mathlib
import Definitions.hex_82.hex_7c.Def_GroundTheory_GlobalFields_GlobalReciprocity_NormSquare
import Definitions.hex_0c.hex_b8.Def_GroundTheory_GlobalFields_GlobalReciprocity_RealPlacesQuadratic
import Definitions.hex_aa.hex_d7.Def_GroundTheory_GlobalFields_NormResidueSymbol_Functorial
import Definitions.hex_b4.hex_58.Def_GroundTheory_GlobalFields_GlobalReciprocity_RealPlaces
import Theorems.hex_9f.hex_9f.Thm_GroundTheory_Global_IdeleClassLimit_abstractSymbol_mk_infiniteEmbedding_of_isReal
import Theorems.hex_52.hex_cd.Thm_GroundTheory_Global_IdeleClassLimit_abstractSymbol_mk_infiniteEmbedding_of_not_isReal
import Theorems.hex_1e.hex_31.Thm_GroundTheory_Global_infiniteLocalSymbol_of_not_isReal
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
set_option autoImplicit false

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
variable (K L : FiniteSubfield) [hKL : Fact (K ≤ L)]
  [(L.1.fixingSubgroup.subgroupOf K.1.fixingSubgroup).Normal] [IsMulCommutative (L.1 ≃ₐ[K.1] L.1)]
theorem solution (v : InfinitePlace K.1) (x : v.Completionˣ) :
    abstractSymbol K L (IdeleClassGroup.mk K.1 (infiniteEmbedding v x)) =
      Abelianization.of (infiniteLocalSymbol L.1 v x) := by
  by_cases hv : v.IsReal
  · exact abstractSymbol_mk_infiniteEmbedding_of_isReal K L v hv x
  · rw [abstractSymbol_mk_infiniteEmbedding_of_not_isReal K L v hv x,
      infiniteLocalSymbol_of_not_isReal L.1 v hv, MonoidHom.one_apply, map_one]
