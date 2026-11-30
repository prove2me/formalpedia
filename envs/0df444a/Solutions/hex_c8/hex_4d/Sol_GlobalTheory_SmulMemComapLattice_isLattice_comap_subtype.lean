-- Prove2me | solution 1 for GlobalTheory.SmulMemComapLattice.isLattice_comap_subtype
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-24T21:13:36.8418+00:00
-- url     : https://prove2.me/submissions/c92631b5-6c6f-4390-a64b-69fc8f0ff8ef

import Mathlib
import Definitions.hex_e5.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsLatticeComapSubtype
import Theorems.hex_0d.hex_a4.Thm_GlobalTheory_SmulMemComapLattice_exists_smul_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.SmulMemComapLattice
open NumberField
namespace GlobalTheory.SmulMemComapLattice
theorem _root_.solution {K V : Type} [Field K] [NumberField K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
    (Λ : Submodule (𝓞 K) V) (hΛ : Submodule.IsLattice K Λ) (W : Submodule K V) :
    Submodule.IsLattice K (Submodule.comap (LinearMap.restrictScalars (𝓞 K) W.subtype) Λ) := by
  refine ⟨?_, ?_⟩
  · have hinj : Function.Injective (LinearMap.restrictScalars (𝓞 K) W.subtype) :=
      W.injective_subtype
    refine Submodule.fg_of_fg_map_injective _ hinj ?_
    exact Submodule.FG.of_le hΛ.fg (Submodule.map_comap_le _ _)
  · rw [eq_top_iff]
    intro w _
    obtain ⟨a, ha, haw⟩ := exists_smul_mem Λ hΛ.span_eq_top (w : V)
    have haK : algebraMap (𝓞 K) K a ≠ 0 := by simpa using ha
    have hw : w = (algebraMap (𝓞 K) K a)⁻¹ • (a • w) := by
      rw [← algebraMap_smul K a w, smul_smul, inv_mul_cancel₀ haK, one_smul]
    rw [hw]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    simpa using haw
end GlobalTheory.SmulMemComapLattice
