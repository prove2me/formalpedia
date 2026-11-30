-- Prove2me | solution 1 for GlobalTheory.exists_injective_full_comap_map_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T06:56:09.877848+00:00
-- url     : https://prove2.me/submissions/1baee01d-d32d-4773-ae58-8772b325ce11

import Mathlib
import Definitions.hex_8a.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorusExt
import Definitions.hex_60.hex_dd.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_ConjSymm
import Definitions.hex_ca.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinitelyGeneratedLatticeFullEmbedding
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul



set_option autoImplicit false
open NumberField ReciprocityTheory.GeometryOfNumbersTheory GlobalTheory.LieHt
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution : ∀ (K : Type) [Field K] [NumberField K] (m : ℕ) (W : Submodule (𝓞 K) (Fin m → K)), W.FG → ∃ α : (Fin (latRank K W) → K) →ₗ[K] (Fin m → K), Function.Injective α ∧ Full (W.comap (α.restrictScalars (𝓞 K))) ∧ (W.comap (α.restrictScalars (𝓞 K))).map (α.restrictScalars (𝓞 K)) = W := by
  intro K _ _ m W hW
  let S : Submodule K (Fin m → K) := Submodule.span K (W : Set (Fin m → K))
  let b : Module.Basis (Fin (latRank K W)) K S := Module.finBasisOfFinrankEq K S rfl
  let α : (Fin (latRank K W) → K) →ₗ[K] (Fin m → K) := S.subtype ∘ₗ b.equivFun.symm.toLinearMap
  have hinj : Function.Injective α := S.injective_subtype.comp b.equivFun.symm.injective
  have hrange : LinearMap.range α = S := by
    simp only [α]
    rw [LinearMap.range_comp, LinearEquiv.range, Submodule.map_top, Submodule.range_subtype]
  have hmap : (W.comap (α.restrictScalars (𝓞 K))).map (α.restrictScalars (𝓞 K)) = W := by
    apply Submodule.map_comap_eq_self
    intro x hx
    have hxS : x ∈ LinearMap.range α := by
      rw [hrange]; exact Submodule.subset_span hx
    obtain ⟨y, hy⟩ := hxS
    exact ⟨y, hy⟩
  refine ⟨α, hinj, ⟨?_, ?_⟩, hmap⟩
  · apply Submodule.fg_of_fg_map_injective (α.restrictScalars (𝓞 K)) hinj
    rw [hmap]; exact hW
  · apply Submodule.map_injective_of_injective hinj
    have himg : α '' ((W.comap (α.restrictScalars (𝓞 K)) : Submodule (𝓞 K) _) : Set _) = (W : Set (Fin m → K)) := by
      have := congrArg (fun T : Submodule (𝓞 K) (Fin m → K) => (T : Set (Fin m → K))) hmap
      simpa only [Submodule.map_coe, LinearMap.coe_restrictScalars] using this
    rw [Submodule.map_span, himg, Submodule.map_top, hrange]
end GlobalTheory
