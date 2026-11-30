-- Prove2me | solution 1 for DiscreteGroups.sglob.DzCliff.exists_common_eigenvector
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T11:10:28.143909+00:00
-- url     : https://prove2.me/submissions/584f223c-7039-4841-9082-08ab2c75d108

import Mathlib
import Definitions.hex_44.hex_7d.Def_Development_DiscreteGroups_GlobalIrreducibility_DzCliff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module Polynomial
set_option linter.all false
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzCliff
variable {W V : Type*} [Group W] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
namespace DiscreteGroups.sglob.DzCliff
theorem _root_.solution (S : Set (End ℂ V)) (hS : ∀ f ∈ S, ∀ g ∈ S, f * g = g * f)
    (U : Submodule ℂ V) (hU : U ≠ ⊥) (hUS : ∀ f ∈ S, ∀ v ∈ U, f v ∈ U) :
    ∃ u ∈ U, u ≠ 0 ∧ ∀ f ∈ S, ∃ c : ℂ, f u = c • u := by
  classical
  let P : Submodule ℂ V → Prop := fun X => X ≤ U ∧ X ≠ ⊥ ∧ ∀ f ∈ S, ∀ v ∈ X, f v ∈ X
  have hex : ∃ k, ∃ X, P X ∧ finrank ℂ X = k := ⟨_, U, ⟨le_rfl, hU, hUS⟩, rfl⟩
  obtain ⟨X, hX, hXk⟩ := Nat.find_spec hex
  have hmin : ∀ Y, P Y → finrank ℂ X ≤ finrank ℂ Y := fun Y hY => hXk ▸ Nat.find_min' hex ⟨Y, hY, rfl⟩
  obtain ⟨u, huX, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hX.2.1
  refine ⟨u, hX.1 huX, hu0, fun f hf => ?_⟩
  haveI : Nontrivial X := Submodule.nontrivial_iff_ne_bot.mpr hX.2.1
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue (f.restrict (fun v hv => hX.2.2 f hf v hv))
  obtain ⟨x, hx⟩ := hc.exists_hasEigenvector
  have hx' : f (x : V) = c • (x : V) := by
    have := Module.End.mem_eigenspace_iff.mp hx.1
    simpa [LinearMap.restrict_apply] using congrArg Subtype.val this
  let Y : Submodule ℂ V := X ⊓ f.eigenspace c
  have hY : P Y := by
    refine ⟨le_trans inf_le_left hX.1, ?_, fun g hg v hv => ⟨hX.2.2 g hg v hv.1, Module.End.mem_eigenspace_iff.mpr
      (by rw [← Module.End.mul_apply, hS f hf g hg, Module.End.mul_apply, Module.End.mem_eigenspace_iff.mp hv.2,
        map_smul])⟩⟩
    intro hbot
    have hxY : (x : V) ∈ Y := ⟨x.2, Module.End.mem_eigenspace_iff.mpr hx'⟩
    rw [hbot, Submodule.mem_bot] at hxY
    exact hx.2 (Subtype.ext hxY)
  have hYX : Y = X := Submodule.eq_of_le_of_finrank_le inf_le_left (hmin Y hY)
  have huY : u ∈ Y := hYX ▸ huX
  exact ⟨c, Module.End.mem_eigenspace_iff.mp huY.2⟩
end DiscreteGroups.sglob.DzCliff
