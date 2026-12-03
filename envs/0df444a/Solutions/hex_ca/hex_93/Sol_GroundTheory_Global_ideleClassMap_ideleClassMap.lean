-- Prove2me | solution 1 for GroundTheory.Global.ideleClassMap_ideleClassMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T05:17:24.583965+00:00
-- url     : https://prove2.me/submissions/77055271-67e9-4803-9e96-fc50884952b0

import Mathlib
import Definitions.hex_39.hex_95.Def_GroundTheory_GlobalFields_IdeleGroups_IdeleNorms_BaseChange
import Definitions.hex_d3.hex_54.Def_GroundTheory_GlobalFields_IdeleGroups_IdeleNorms_InfiniteAdeleRingMapInfiniteAdeleRingMap
import Theorems.hex_fc.hex_d1.Thm_GroundTheory_Global_ideleEmbedding_ideleEmbedding
import Theorems.hex_14.hex_da.Thm_GroundTheory_Global_IdeleClassGroup_mk_surjective
import Theorems.hex_22.hex_ce.Thm_GroundTheory_Global_ideleClassMap_mk
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
attribute [local simp] GroundTheory.Global.ideleClassMap_mk



set_option autoImplicit false
open GroundTheory GroundTheory.Global
open IsDedekindDomain NumberField
open scoped NumberField.AdeleRing NumberField.LiesOver
noncomputable section
open AdeleBaseChange
variable {K L M : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Field M]
  [NumberField M] [Algebra K L] [Algebra L M] [Algebra K M] [IsScalarTower K L M]
namespace GroundTheory.Global
theorem _root_.solution (c : IdeleClassGroup K) :
    ideleClassMap L M (ideleClassMap K L c) = ideleClassMap K M c := by
  obtain ⟨x, rfl⟩ := IdeleClassGroup.mk_surjective K c
  rw [ideleClassMap_mk, ideleClassMap_mk, ideleClassMap_mk, ideleEmbedding_ideleEmbedding]
end GroundTheory.Global
