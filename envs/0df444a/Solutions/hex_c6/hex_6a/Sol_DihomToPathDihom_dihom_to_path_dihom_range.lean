-- Prove2me | solution 1 for DihomToPathDihom.dihom_to_path_dihom_range
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T08:55:40.310182+00:00
-- url     : https://prove2.me/submissions/192d3cc8-193a-42f1-a9ee-197a3e6a2293

import Definitions.hex_3a.hex_20.Def_Lean4_fundamental_category
import Definitions.hex_64.hex_ac.Def_Lean4_dihomotopy_flip
import Definitions.hex_cc.hex_b6.Def_Lean4_dihomotopy_to_path_dihomotopy
import Theorems.hex_cb.hex_13.Thm_DirectedMap_Dihomotopy_sourceToPath_range
import Theorems.hex_8d.hex_54.Thm_DirectedMap_Dihomotopy_pathToTarget_range
import Theorems.hex_06.hex_c3.Thm_DirectedMap_coe_coe
import Theorems.hex_da.hex_95.Thm_DirectedMap_coe_comp
import Theorems.hex_ec.hex_b3.Thm_DirectedMap_coe_const
import Theorems.hex_5b.hex_4e.Thm_DirectedMap_coe_id
import Theorems.hex_3f.hex_c5.Thm_DirectedMap_coe_to_continuous_map
import Theorems.hex_22.hex_c2.Thm_DirectedMap_comp_apply
import Theorems.hex_3e.hex_7c.Thm_DirectedMap_comp_assoc
import Theorems.hex_90.hex_66.Thm_DirectedMap_comp_const
import Theorems.hex_59.hex_2e.Thm_DirectedMap_comp_id
import Theorems.hex_1f.hex_2c.Thm_DirectedMap_const_apply
import Theorems.hex_4a.hex_c6.Thm_DirectedMap_const_comp
import Theorems.hex_92.hex_ff.Thm_DirectedMap_id_apply
import Theorems.hex_0b.hex_71.Thm_DirectedMap_id_comp
import Theorems.hex_88.hex_70.Thm_DirectedMap_prod_const_fst_apply
import Theorems.hex_b6.hex_9e.Thm_DirectedMap_prod_const_snd_apply
import Theorems.hex_91.hex_88.Thm_DirectedMap_toFun_eq_coe
import Theorems.hex_16.hex_4d.Thm_Fraction_Fraction_coe
import Theorems.hex_29.hex_e6.Thm_Fraction_ofPos_coe
import Theorems.hex_ea.hex_1b.Thm_P2M_DirectedMap_Dihomotopy_hcomp__range_10946f34ad21
attribute [local simp] DirectedMap.coe_coe
attribute [local simp] DirectedMap.coe_comp
attribute [local simp] DirectedMap.coe_const
attribute [local simp] DirectedMap.coe_id
attribute [local simp] DirectedMap.coe_to_continuous_map
attribute [local simp] DirectedMap.comp_apply
attribute [local simp] DirectedMap.comp_assoc
attribute [local simp] DirectedMap.comp_const
attribute [local simp] DirectedMap.comp_id
attribute [local simp] DirectedMap.const_apply
attribute [local simp] DirectedMap.const_comp
attribute [local simp] DirectedMap.id_apply
attribute [local simp] DirectedMap.id_comp
attribute [local simp] DirectedMap.prod_const_fst_apply
attribute [local simp] DirectedMap.prod_const_snd_apply
attribute [local simp] DirectedMap.toFun_eq_coe
attribute [local simp] Fraction.Fraction_coe
attribute [local simp] Fraction.ofPos_coe



set_option autoImplicit true
universe u
open DirectedMap
open scoped unitInterval
noncomputable section
open DihomToPathDihom
variable {X : dTopCat} {f g : D(I, X)}
namespace DihomToPathDihom
theorem _root_.solution (F : Dihomotopy f g) :
    Set.range (dihom_to_path_dihom F) ⊆ Set.range F := by
  unfold dihom_to_path_dihom
  let A := DirectedMap.Dihomotopy.SourceToPath (F.eval_at_right 0)
  let B := dihom_to_dihom_of_paths F
  let C := DirectedMap.Dihomotopy.PathToTarget (F.eval_at_right 1)

  have hA : Set.range A ⊆ Set.range F := by
    dsimp [A]
    rw [DirectedMap.Dihomotopy.sourceToPath_range]
    rintro x ⟨t, ht⟩
    use (t, 0)
    exact ht

  have hB : Set.range B ⊆ Set.range F := fun x h => h
  have hC : Set.range C ⊆ Set.range F := by
    dsimp [C]
    rw [DirectedMap.Dihomotopy.pathToTarget_range]
    rintro x ⟨t, ht⟩
    use (t, 1)
    exact ht

  apply subset_trans (Dihomotopy.hcomp'_range (A.hcomp' B _) C _) (Set.union_subset ?_ hC)
  exact subset_trans (Dihomotopy.hcomp'_range A B _) (Set.union_subset hA hB)
end DihomToPathDihom
