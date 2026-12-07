-- Prove2me | solution 1 for GroundTheory.Global.isUnramifiedEverywhere_hilbertClassField
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T07:54:42.987698+00:00
-- url     : https://prove2.me/submissions/ab8d9ef8-1ec2-42ec-9923-be90bad7705a

import Mathlib
import Definitions.hex_f5.hex_f5.Def_GroundTheory_GlobalFields_ClassFieldConsequences_TrivialModulus
import Definitions.hex_6e.hex_e6.Def_GroundTheory_GlobalFields_ClassFieldConsequences_HilbertClassField
import Theorems.hex_b0.hex_df.Thm_GroundTheory_Global_range_ideleClassNorm_hilbertClassField
import Theorems.hex_bf.hex_c0.Thm_GroundTheory_Global_IdeleGroup_infiniteEmbedding_mem_standardOpenSubgroup
import Theorems.hex_c6.hex_fc.Thm_GroundTheory_Global_Modulus_ramificationIdx_rayClassField_eq_one
import Theorems.hex_b5.hex_eb.Thm_GroundTheory_Global_ideleSymbol_infiniteEmbedding
import Theorems.hex_ec.hex_34.Thm_GroundTheory_Global_infiniteLocalSymbol_eq_one_iff
import Theorems.hex_07.hex_c1.Thm_GroundTheory_Global_isUnramifiedIn_iff_ramificationIdx
import Theorems.hex_a7.hex_f9.Thm_GroundTheory_LocalField_FormalGroup_Hom_one_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
attribute [local simp] GroundTheory.Global.ideleSymbol_infiniteEmbedding



set_option autoImplicit false
open GroundTheory GroundTheory.Global
open IsDedekindDomain NumberField IntermediateField IdeleGroup SemiLocal
open GroundTheory.LocalField (restrictAb le_maximalAbelianExtension)
open scoped nonZeroDivisors
noncomputable section
universe u
variable (K : Type u) [Field K] [NumberField K] (Ω : Type u) [Field Ω] [Algebra K Ω] [IsAlgClosed Ω]
namespace GroundTheory.Global
theorem _root_.solution :
    IsUnramifiedEverywhere K (hilbertClassField K Ω) := by
  refine ⟨fun v ↦ ?_, fun v ↦ ?_⟩
  · rw [isUnramifiedIn_iff_ramificationIdx]
    intro w hw
    have := hw
    exact (Modulus.one : Modulus K).ramificationIdx_rayClassField_eq_one Ω
      (Modulus.not_dvd_one_ideal v) w
  · rw [← infiniteLocalSymbol_eq_one_iff]
    ext1 x
    have hx : IdeleClassGroup.mk K (infiniteEmbedding v x) ∈
        (ideleClassNorm K (hilbertClassField K Ω)).range := by
      rw [range_ideleClassNorm_hilbertClassField]
      exact ⟨_, infiniteEmbedding_mem_standardOpenSubgroup v x, rfl⟩
    rw [← ker_reciprocityMap, MonoidHom.mem_ker, reciprocityMap_mk,
      ideleSymbol_infiniteEmbedding] at hx
    rw [hx, MonoidHom.one_apply]
end GroundTheory.Global
