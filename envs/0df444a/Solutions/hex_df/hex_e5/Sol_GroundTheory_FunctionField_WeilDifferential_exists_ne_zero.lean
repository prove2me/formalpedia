-- Prove2me | solution 1 for GroundTheory.FunctionField.WeilDifferential.exists_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T17:37:54.868288+00:00
-- url     : https://prove2.me/submissions/c18a2ac8-4db1-4686-bc1c-e219a5c46edd

import Mathlib
import Definitions.hex_ae.hex_b7.Def_GroundTheory_FunctionField_PlaceDefs
import Definitions.hex_b7.hex_17.Def_GroundTheory_FunctionField_PlaceBasic
import Definitions.hex_a9.hex_fa.Def_GroundTheory_FunctionField_Approximation
import Definitions.hex_54.hex_2e.Def_GroundTheory_FunctionField_Divisor
import Definitions.hex_8e.hex_c1.Def_GroundTheory_FunctionField_DivisorDegree
import Definitions.hex_18.hex_9b.Def_GroundTheory_FunctionField_Repartition
import Definitions.hex_fa.hex_5c.Def_GroundTheory_FunctionField_ExistsBoundDegSubFinrankL
import Definitions.hex_c8.hex_01.Def_GroundTheory_FunctionField_WeilDifferential
import Theorems.hex_4a.hex_26.Thm_GroundTheory_FunctionField_Divisor_finrank_weilSpace
import Theorems.hex_50.hex_52.Thm_GroundTheory_FunctionField_Divisor_exists_indexOfSpeciality_pos
import Theorems.hex_61.hex_3c.Thm_GroundTheory_FunctionField_Pic_deg_mk
import Theorems.hex_20.hex_85.Thm_GroundTheory_FunctionField_Place_ordHom_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.FunctionField.Pic.deg_mk
attribute [local simp] GroundTheory.FunctionField.Place.ordHom_apply



set_option autoImplicit false
open GroundTheory GroundTheory.FunctionField
open Module Repartition
variable {k K : Type*} [Field k] [Field K] [Algebra k K] [IsFunctionField k K]
open Divisor
open GroundTheory.FunctionField.WeilDifferential
namespace GroundTheory.FunctionField.WeilDifferential
theorem _root_.solution : ∃ ω : WeilDifferential k K, ω ≠ 0 := by
  obtain ⟨D, hD⟩ := exists_indexOfSpeciality_pos (k := k) (K := K)
  rw [← finrank_weilSpace] at hD
  have hne : weilSpace D ≠ ⊥ := by
    intro h
    rw [h] at hD
    simp at hD
  obtain ⟨φ, hφmem, hφ⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  refine ⟨mk φ ⟨D, hφmem⟩, fun h => hφ ?_⟩
  have := congrArg toDual h
  rwa [toDual_mk, map_zero] at this
end GroundTheory.FunctionField.WeilDifferential
