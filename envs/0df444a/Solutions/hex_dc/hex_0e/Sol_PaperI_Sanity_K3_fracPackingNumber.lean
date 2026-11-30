-- Prove2me | solution 1 for PaperI.Sanity.K3_fracPackingNumber
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T03:08:28.935891+00:00
-- url     : https://prove2.me/submissions/914124d3-f1ce-4987-9957-6771d5290257

module
public import Mathlib
public import Definitions.hex_ec.hex_21.Def_ErdosPaperI_SimpleGraphBridge
public import Definitions.hex_ba.hex_f5.Def_ErdosPaperI_SimpleGraphBridgeSanity
public import Theorems.hex_94.hex_e9.Thm_PaperI_Sanity_K3_cliqueFinset
public import Theorems.hex_fc.hex_db.Thm_ErdosPaperI_FiniteLP_toE_apply
public import Theorems.hex_7e.hex_a1.Thm_PaperI_isFracTrianglePacking_zero
public import Theorems.hex_4d.hex_5a.Thm_PaperI_le_fracPackingNumber
public import Theorems.hex_c5.hex_07.Thm_PaperI_packing_le_cover
attribute [local simp] ErdosPaperI.FiniteLP.toE_apply



set_option autoImplicit true
@[expose] public section
public section
open PaperI PaperI.Sanity
open Finset
namespace PaperI.Sanity
theorem _root_.solution : fracPackingNumber (⊤ : SimpleGraph (Fin 3)) = 1 := by
  apply le_antisymm
  · refine csSup_le ⟨0, fun _ => 0, isFracTrianglePacking_zero _, by simp⟩ ?_
    rintro _ ⟨w, hw, rfl⟩
    have hy : IsFracTriangleCover (⊤ : SimpleGraph (Fin 3))
        (fun e => if e = s(0, 1) then 1 else 0) := by
      refine ⟨fun e => by dsimp only; split_ifs <;> norm_num, fun t ht => ?_⟩
      rw [K3_cliqueFinset, mem_singleton] at ht
      subst ht
      have hmem : s(0, 1) ∈ edgesIn (⊤ : SimpleGraph (Fin 3)) univ := by decide
      exact le_trans (by simp) (single_le_sum (fun e _ => by split_ifs <;> norm_num) hmem)
    refine le_trans (packing_le_cover _ hw hy) (le_of_eq ?_)
    simp
  · have hw : IsFracTrianglePacking (⊤ : SimpleGraph (Fin 3)) (fun _ => 1) := by
      refine ⟨fun _ => zero_le_one, fun e _ => ?_⟩
      rw [K3_cliqueFinset]
      exact le_trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        fun _ _ _ => zero_le_one) (by simp)
    simpa [K3_cliqueFinset] using le_fracPackingNumber _ hw
end PaperI.Sanity
