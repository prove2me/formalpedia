-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Lap.LemK.exists_commuting_projection_image
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T14:04:59.476392+00:00
-- url     : https://prove2.me/submissions/78701e5b-71ed-4da2-8721-d4607434e4ce

import Definitions.hex_71.hex_5e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_GeneratedSubmoduleStableUnderAction
import Definitions.hex_18.hex_3a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_ExistsIrreducibleHighestWeightSubmodule
import Definitions.hex_76.hex_c1.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_BochnerInequality_CasimirGapAtNoncompactWeight
import Definitions.hex_42.hex_ed.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_ExistsCommutingProjectionImage
import Theorems.hex_2c.hex_09.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_dualTensorAction_mem
import Theorems.hex_e9.hex_50.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_generated_submodule_stable_under_action
import Theorems.hex_ee.hex_ce.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_le_generatedSubmodule_dual
import Theorems.hex_ae.hex_a8.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_mem_pi_submodule_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.LemK
open ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}
variable {M : Type*} [AddCommGroup M] [Module ℂ M] {E : Fin n → Fin n → Module.End ℂ M}
  {N : Type*} [AddCommGroup N] [Module ℂ N] {EN : Fin n → Fin n → Module.End ℂ N}
namespace ReciprocityTheory.ChartRestriction.DS.Lap.LemK
theorem _root_.solution (V : Submodule ℂ M)
    (hGen : ∀ f : Fin n → M, (∀ c, f c ∈ genSub E V) →
      f ∈ genSub (tensVd E) (Submodule.pi Set.univ fun _ => V))
    (P : Module.End ℂ (Fin n → M)) (hPg : ∀ f : Fin n → M, (∀ c, f c ∈ genSub E V) → ∀ c, P f c ∈ genSub E V)
    (hPc : ∀ a b, Commute P (tensVd E a b)) (φ : (Fin n → M) →ₗ[ℂ] N)
    (hφ : ∀ (a b : Fin n) (f : Fin n → M), (∀ c, f c ∈ genSub E V) → φ (tensVd E a b f) = EN a b (φ f))
    {x : Fin n → M} (hx : ∀ c, x c ∈ genSub E V) (hPx : φ (P x) ≠ 0) :
    ∃ u : Fin n → M, (∀ c, u c ∈ V) ∧ φ (P u) ≠ 0 := by
  by_contra hcon
  push Not at hcon
  have hGs : ∀ a b, ∀ v ∈ genSub E V, E a b v ∈ genSub E V := fun a b v hv => generated_submodule_stable_under_action V a b hv
  set T : Submodule ℂ (Fin n → M) :=
    Submodule.pi Set.univ (fun _ => genSub E V) ⊓ LinearMap.ker (φ ∘ₗ P) with hT
  have hle : genSub (tensVd E) (Submodule.pi Set.univ fun _ => V) ≤ T := by
    unfold genSub
    refine sInf_le ⟨fun u hu => ⟨mem_pi_submodule_iff.2 fun c => le_generatedSubmodule_dual V (mem_pi_submodule_iff.1 hu c), ?_⟩,
      fun a b v hv => ⟨mem_pi_submodule_iff.2 (dualTensorAction_mem hGs a b (mem_pi_submodule_iff.1 hv.1)), ?_⟩⟩
    · exact LinearMap.mem_ker.2 (hcon u (mem_pi_submodule_iff.1 hu))
    · have hv2 : φ (P v) = 0 := LinearMap.mem_ker.1 hv.2
      refine LinearMap.mem_ker.2 ?_
      rw [LinearMap.comp_apply]
      have hc := (hPc a b).eq
      have : P (tensVd E a b v) = tensVd E a b (P v) := by
        rw [← Module.End.mul_apply, hc, Module.End.mul_apply]
      rw [this, hφ a b _ (hPg v (mem_pi_submodule_iff.1 hv.1)), hv2, map_zero]
  have hxT := hle (hGen x hx)
  exact hPx (LinearMap.mem_ker.1 hxT.2)
end ReciprocityTheory.ChartRestriction.DS.Lap.LemK
