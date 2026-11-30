-- Prove2me | solution 1 for Scott1980.Neighborhood.Exercise419.condT_bot
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T16:22:02.920215+00:00
-- url     : https://prove2.me/submissions/8abe63e9-f7bd-4317-a09d-03157698612d

import Definitions.hex_75.hex_80.Def_Scott1980_Neighborhood_Example44
import Definitions.hex_be.hex_2e.Def_Scott1980_Neighborhood_Exercise326
import Definitions.hex_31.hex_25.Def_Scott1980_Neighborhood_Exercise419
import Theorems.hex_54.hex_f6.Thm_Scott1980_Neighborhood_Exercise419_headValC_nil
import Theorems.hex_8f.hex_71.Thm_Scott1980_Neighborhood_Exercise419_headValC_false
import Theorems.hex_83.hex_08.Thm_Scott1980_Neighborhood_Exercise419_headValC_true
import Theorems.hex_39.hex_85.Thm_Scott1980_Neighborhood_Exercise419_emptyMap_strElem
import Theorems.hex_99.hex_a4.Thm_Scott1980_Neighborhood_Exercise419_emptyMap_strBot
import Theorems.hex_58.hex_cc.Thm_Scott1980_Neighborhood_Exercise419_zeroMap_strElem
import Theorems.hex_44.hex_6b.Thm_Scott1980_Neighborhood_Exercise419_zeroMap_strBot
import Theorems.hex_32.hex_e6.Thm_Scott1980_Neighborhood_Exercise419_oneMap_strElem
import Theorems.hex_98.hex_9b.Thm_Scott1980_Neighborhood_Exercise419_oneMap_strBot
import Theorems.hex_89.hex_50.Thm_P2M_Scott1980_Neighborhood_ApproximableMap__mem_toElementMap__b047a4182865
import Theorems.hex_19.hex_76.Thm_Scott1980_Neighborhood_ApproximableMap_comp_rel
import Theorems.hex_bb.hex_97.Thm_Scott1980_Neighborhood_ApproximableMap_ext
import Theorems.hex_74.hex_10.Thm_Scott1980_Neighborhood_ApproximableMap_idMap_rel
import Theorems.hex_3a.hex_38.Thm_Scott1980_Neighborhood_ApproximableMap_iterMap_succ
import Theorems.hex_5f.hex_44.Thm_Scott1980_Neighborhood_ApproximableMap_iterMap_zero
import Theorems.hex_fe.hex_9c.Thm_Scott1980_Neighborhood_ApproximableMap_mem_fixElement
import Theorems.hex_b2.hex_d7.Thm_Scott1980_Neighborhood_ApproximableMap_mem_toElementMap
import Theorems.hex_bf.hex_32.Thm_Scott1980_Neighborhood_ApproximableMap_toElementMap_idMap
import Theorems.hex_74.hex_7e.Thm_Scott1980_Neighborhood_Example44_C_master
import Theorems.hex_6f.hex_71.Thm_Scott1980_Neighborhood_ExampleB_prepend_nil
import Theorems.hex_c0.hex_a6.Thm_Scott1980_Neighborhood_Exercise326_cond_rel
import Theorems.hex_0d.hex_4b.Thm_Scott1980_Neighborhood_Exercise326_cond_toElementMap_mem
import Theorems.hex_27.hex_38.Thm_Scott1980_Neighborhood_NeighborhoodSystem_mem_principal
attribute [local simp] P2M_Scott1980_Neighborhood_ApproximableMap__mem_toElementMap__b047a4182865
attribute [local simp] Scott1980.Neighborhood.ApproximableMap.comp_rel
attribute [local simp] Scott1980.Neighborhood.ApproximableMap.idMap_rel
attribute [local simp] Scott1980.Neighborhood.ApproximableMap.iterMap_succ
attribute [local simp] Scott1980.Neighborhood.ApproximableMap.iterMap_zero
attribute [local simp] Scott1980.Neighborhood.ApproximableMap.mem_fixElement
attribute [local simp] Scott1980.Neighborhood.ApproximableMap.mem_toElementMap
attribute [local simp] Scott1980.Neighborhood.ApproximableMap.toElementMap_idMap
attribute [local simp] Scott1980.Neighborhood.Example44.C_master
attribute [local simp] Scott1980.Neighborhood.ExampleB.prepend_nil
attribute [local simp] Scott1980.Neighborhood.Exercise326.cond_rel
attribute [local simp] Scott1980.Neighborhood.NeighborhoodSystem.mem_principal


attribute [local simp] Scott1980.Neighborhood.Exercise419.headValC_nil
attribute [local simp] Scott1980.Neighborhood.Exercise419.headValC_false
attribute [local simp] Scott1980.Neighborhood.Exercise419.headValC_true
attribute [local simp] Scott1980.Neighborhood.Exercise419.emptyMap_strElem
attribute [local simp] Scott1980.Neighborhood.Exercise419.emptyMap_strBot
attribute [local simp] Scott1980.Neighborhood.Exercise419.zeroMap_strElem
attribute [local simp] Scott1980.Neighborhood.Exercise419.zeroMap_strBot
attribute [local simp] Scott1980.Neighborhood.Exercise419.oneMap_strElem
attribute [local simp] Scott1980.Neighborhood.Exercise419.oneMap_strBot

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise419
open Scott1980.Neighborhood NeighborhoodSystem ApproximableMap ExampleB Example44
variable {β : Type*}
local notation "𝕥" => Example23.trueElt
local notation "𝕗" => Example23.falseElt
namespace Scott1980.Neighborhood.Exercise419
theorem _root_.solution (x y : T.Element) :
    (Exercise326.cond T).toElementMap (pair T.bot (pair x y)) = T.bot := by
  apply Element.ext
  intro Z
  rw [Exercise326.cond_toElementMap_mem]
  constructor
  · rintro (⟨h0, _⟩ | ⟨h1, _⟩ | rfl)
    · rw [NeighborhoodSystem.mem_bot] at h0; exact absurd h0 Exercise326.zero_ne_master
    · rw [NeighborhoodSystem.mem_bot] at h1; exact absurd h1 Exercise326.one_ne_master
    · exact T.bot.master_mem
  · intro h
    rw [NeighborhoodSystem.mem_bot] at h
    exact Or.inr (Or.inr h)
end Scott1980.Neighborhood.Exercise419
