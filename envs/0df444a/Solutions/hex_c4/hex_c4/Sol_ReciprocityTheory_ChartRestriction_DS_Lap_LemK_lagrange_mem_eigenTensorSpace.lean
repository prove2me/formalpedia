-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Lap.LemK.lagrange_mem_eigenTensorSpace
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T14:24:16.60092+00:00
-- url     : https://prove2.me/submissions/8795b1ca-a76f-4701-86f6-dcc790bb7fe7

import Definitions.hex_c9.hex_ec.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_PartialSumRootNonneg
import Definitions.hex_eb.hex_35.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_ProdShiftEqAevalProd
import Theorems.hex_b3.hex_84.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_prodShift_eq_aeval_prod
import Theorems.hex_1a.hex_8d.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_mem_eigenTensorSpace_gen_iff
import Theorems.hex_1b.hex_3f.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_lagrange_mem_generated

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Polynomial
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.LemK
open ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}
variable {M : Type*} [AddCommGroup M] [Module ℂ M] {E : Fin n → Fin n → Module.End ℂ M}
  {V : Submodule ℂ M}
namespace ReciprocityTheory.ChartRestriction.DS.Lap.LemK
theorem _root_.solution {θ : Fin n → ℝ}
    (hK1 : ∀ f : Fin n → M, (∀ c, f c ∈ genSub E V) → prodShift (eeV E) θ f = 0) (s : Fin n)
    {f : Fin n → M} (hf : ∀ c, f c ∈ genSub E V) :
    aeval (eeV E) (k3bP θ s) f ∈ Xs (eeV E) (genSub E V) (θ s) := by
  rw [mem_eigenTensorSpace_gen_iff]
  refine ⟨lagrange_mem_generated _ hf, ?_⟩
  have h := hK1 f hf
  rw [prodShift_eq_aeval_prod, ← Finset.mul_prod_erase univ (fun t => X - C ((θ t : ℝ) : ℂ)) (mem_univ s),
    map_mul, Module.End.mul_apply, map_sub, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one,
    LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, sub_eq_zero] at h
  exact h
end ReciprocityTheory.ChartRestriction.DS.Lap.LemK
