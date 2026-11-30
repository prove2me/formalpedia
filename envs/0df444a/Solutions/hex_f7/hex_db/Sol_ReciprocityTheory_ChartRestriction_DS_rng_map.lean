-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.rng_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T15:32:29.507713+00:00
-- url     : https://prove2.me/submissions/0b415649-7259-4fcb-8781-e93ff5797ba0

import Definitions.hex_76.hex_c1.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_BochnerInequality_CasimirGapAtNoncompactWeight
import Definitions.hex_68.hex_ac.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_CFPrimeB
import Definitions.hex_8c.hex_29.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_LowFock
import Definitions.hex_fa.hex_78.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_CARKinv
import Definitions.hex_64.hex_41.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_CFPrime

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
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}
variable {M : Type*} [AddCommGroup M] [Module ℂ M]
namespace ReciprocityTheory.ChartRestriction.DS
theorem _root_.solution {L L' : Submodule ℂ M} (f : Module.End ℂ M) (hf : ∀ v ∈ L, f v ∈ L')
    {y : TensorProduct ℂ M (Fock n)}
    (hy : y ∈ LinearMap.range (TensorProduct.map L.subtype (LinearMap.id : Fock n →ₗ[ℂ] Fock n))) :
    TensorProduct.map f LinearMap.id y ∈
      LinearMap.range (TensorProduct.map L'.subtype (LinearMap.id : Fock n →ₗ[ℂ] Fock n)) := by
  obtain ⟨z, rfl⟩ := LinearMap.mem_range.mp hy
  have h : (TensorProduct.map L'.subtype (LinearMap.id : Fock n →ₗ[ℂ] Fock n)).comp
      (TensorProduct.map (f.restrict hf) (LinearMap.id : Fock n →ₗ[ℂ] Fock n)) =
      (TensorProduct.map f LinearMap.id).comp
        (TensorProduct.map L.subtype (LinearMap.id : Fock n →ₗ[ℂ] Fock n)) := by
    apply TensorProduct.ext'
    intro u f'
    simp
  exact LinearMap.mem_range.mpr ⟨_, DFunLike.congr_fun h z⟩
end ReciprocityTheory.ChartRestriction.DS
