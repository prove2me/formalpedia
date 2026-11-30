-- Prove2me | solution 1 for BKAR.Forest.unitCube_iff_pair_bounds_of_edges_eq_pair
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T09:37:19.848201+00:00
-- url     : https://prove2.me/submissions/1afc7995-bbf3-497e-b765-f01525618ec2

import Definitions.hex_79.hex_b9.Def_BKAR_CubePartition_SimplexSector_Equiv
import Definitions.hex_08.hex_fc.Def_BKAR_CubePartition_SimplexSector_Pair
import Theorems.hex_16.hex_5c.Thm_BKAR_ForestIndex_ext
import Theorems.hex_b4.hex_3e.Thm_BKAR_Forest_OrderedGrowth_branchIntegralAux_nil
import Theorems.hex_fe.hex_9d.Thm_BKAR_Forest_OrderedGrowth_branchIntegral_nil
import Theorems.hex_01.hex_64.Thm_BKAR_Forest_OrderedGrowth_branchIntegrand_nil
import Theorems.hex_8b.hex_7f.Thm_BKAR_Forest_OrderedGrowth_derivativeOrder_nil
import Theorems.hex_15.hex_58.Thm_BKAR_Forest_OrderedGrowth_params_cons_cons
import Theorems.hex_63.hex_43.Thm_BKAR_Forest_OrderedGrowth_params_cons_nil
import Theorems.hex_10.hex_86.Thm_BKAR_Forest_OrderedGrowth_params_nil
import Theorems.hex_14.hex_51.Thm_BKAR_Forest_edgeParamFinEquivOfOrder_apply_val
import Theorems.hex_2b.hex_83.Thm_BKAR_Forest_emptyActiveEdge_val
import Theorems.hex_48.hex_d4.Thm_BKAR_Forest_mem_unitCube_iff
import Theorems.hex_61.hex_20.Thm_BKAR_Forest_paramValue_mem_Icc
import Theorems.hex_3e.hex_f0.Thm_BKAR_Forest_paramValue_of_mem
import Theorems.hex_9b.hex_8f.Thm_BKAR_Forest_pathMin_cons
import Theorems.hex_4f.hex_c1.Thm_BKAR_Forest_pathMin_nil
import Theorems.hex_2e.hex_ca.Thm_BKAR_edgeBasis_self
import Theorems.hex_9d.hex_68.Thm_BKAR_mixedPartialList_cons
import Theorems.hex_d5.hex_49.Thm_BKAR_mixedPartialList_cons_apply
import Theorems.hex_80.hex_79.Thm_BKAR_mixedPartialList_nil
import Theorems.hex_04.hex_42.Thm_BKAR_mixedPartialList_nil_apply
import Theorems.hex_02.hex_f8.Thm_BKAR_orderedSimplexIntegralAux_cons
import Theorems.hex_36.hex_13.Thm_BKAR_orderedSimplexIntegralAux_nil
import Theorems.hex_df.hex_0e.Thm_BKAR_orderedSimplexIntegral_cons
import Theorems.hex_ed.hex_34.Thm_BKAR_orderedSimplexIntegral_nil
import Theorems.hex_13.hex_91.Thm_BKAR_orderedSimplexParams_cons
import Theorems.hex_18.hex_6a.Thm_BKAR_orderedSimplexParams_nil
import Theorems.hex_d1.hex_35.Thm_BKAR_updateCoord_same_value
import Theorems.hex_82.hex_90.Thm_BKAR_updateCoord_self
import Theorems.hex_b2.hex_59.Thm_BKAR_updateCoord_update_same
attribute [local simp] BKAR.Forest.OrderedGrowth.branchIntegralAux_nil
attribute [local simp] BKAR.Forest.OrderedGrowth.branchIntegral_nil
attribute [local simp] BKAR.Forest.OrderedGrowth.branchIntegrand_nil
attribute [local simp] BKAR.Forest.OrderedGrowth.derivativeOrder_nil
attribute [local simp] BKAR.Forest.OrderedGrowth.params_cons_cons
attribute [local simp] BKAR.Forest.OrderedGrowth.params_cons_nil
attribute [local simp] BKAR.Forest.OrderedGrowth.params_nil
attribute [local simp] BKAR.Forest.edgeParamFinEquivOfOrder_apply_val
attribute [local simp] BKAR.Forest.emptyActiveEdge_val
attribute [local simp] BKAR.Forest.paramValue_of_mem
attribute [local simp] BKAR.Forest.pathMin_cons
attribute [local simp] BKAR.Forest.pathMin_nil
attribute [local simp] BKAR.edgeBasis_self
attribute [local simp] BKAR.mixedPartialList_cons
attribute [local simp] BKAR.mixedPartialList_cons_apply
attribute [local simp] BKAR.mixedPartialList_nil
attribute [local simp] BKAR.mixedPartialList_nil_apply
attribute [local simp] BKAR.orderedSimplexIntegralAux_cons
attribute [local simp] BKAR.orderedSimplexIntegralAux_nil
attribute [local simp] BKAR.orderedSimplexIntegral_cons
attribute [local simp] BKAR.orderedSimplexIntegral_nil
attribute [local simp] BKAR.orderedSimplexParams_cons
attribute [local simp] BKAR.orderedSimplexParams_nil
attribute [local simp] BKAR.updateCoord_same_value
attribute [local simp] BKAR.updateCoord_self
attribute [local simp] BKAR.updateCoord_update_same



set_option autoImplicit false
noncomputable section
open BKAR
open BKAR.Forest
open MeasureTheory
variable {V : Type*} [Fintype V] [DecidableEq V]
namespace BKAR.Forest
theorem _root_.solution
    (F : Forest V) {e₁ e₂ : Edge V}
    (hedges : F.edges = ({e₁, e₂} : Finset (Edge V)))
    (u : F.EdgeParam → ℝ) :
    u ∈ F.unitCube ↔
      0 ≤ F.paramValue u e₁ ∧ F.paramValue u e₁ ≤ 1 ∧
        0 ≤ F.paramValue u e₂ ∧ F.paramValue u e₂ ≤ 1 := by
  have he₁ : e₁ ∈ F.edges := by
    rw [hedges]
    exact Finset.mem_insert_self e₁ {e₂}
  have he₂ : e₂ ∈ F.edges := by
    rw [hedges]
    exact Finset.mem_insert_of_mem (Finset.mem_singleton_self e₂)
  constructor
  · intro hu
    have hcube := (F.mem_unitCube_iff u).mp hu
    exact ⟨(F.paramValue_mem_Icc u hcube e₁).1,
      (F.paramValue_mem_Icc u hcube e₁).2,
      (F.paramValue_mem_Icc u hcube e₂).1,
      (F.paramValue_mem_Icc u hcube e₂).2⟩
  · intro hbounds
    rw [F.mem_unitCube_iff]
    intro p
    rcases F.edgeParam_eq_left_or_right_of_edges_eq_pair hedges p with hp | hp
    · have hp_eq : p = ⟨e₁, he₁⟩ := Subtype.ext hp
      rw [hp_eq]
      have hpair :
          0 ≤ F.paramValue u e₁ ∧ F.paramValue u e₁ ≤ 1 :=
        ⟨hbounds.1, hbounds.2.1⟩
      simpa [F.paramValue_of_mem u he₁] using hpair
    · have hp_eq : p = ⟨e₂, he₂⟩ := Subtype.ext hp
      rw [hp_eq]
      have hpair :
          0 ≤ F.paramValue u e₂ ∧ F.paramValue u e₂ ≤ 1 :=
        ⟨hbounds.2.2.1, hbounds.2.2.2⟩
      simpa [F.paramValue_of_mem u he₂] using hpair
end BKAR.Forest
