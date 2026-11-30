-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.rng_lTensor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T15:32:28.306537+00:00
-- url     : https://prove2.me/submissions/32b0d0d4-7539-4d3a-a37a-3eed47dbfeb8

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
theorem _root_.solution {L : Submodule ℂ M} (g : Module.End ℂ (Fock n)) {y : TensorProduct ℂ M (Fock n)}
    (hy : y ∈ LinearMap.range (TensorProduct.map L.subtype (LinearMap.id : Fock n →ₗ[ℂ] Fock n))) :
    TensorProduct.map LinearMap.id g y ∈
      LinearMap.range (TensorProduct.map L.subtype (LinearMap.id : Fock n →ₗ[ℂ] Fock n)) := by
  obtain ⟨z, rfl⟩ := LinearMap.mem_range.mp hy
  have h : (TensorProduct.map L.subtype (LinearMap.id : Fock n →ₗ[ℂ] Fock n)).comp
      (TensorProduct.map LinearMap.id g) =
      (TensorProduct.map LinearMap.id g).comp
        (TensorProduct.map L.subtype (LinearMap.id : Fock n →ₗ[ℂ] Fock n)) := by
    apply TensorProduct.ext'
    intro u f
    simp
  exact LinearMap.mem_range.mpr ⟨_, DFunLike.congr_fun h z⟩
end ReciprocityTheory.ChartRestriction.DS
