-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.TR.Weyl.sp_expand
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T03:45:05.157602+00:00
-- url     : https://prove2.me/submissions/b42de8cf-bd85-4edd-97b8-94cc0aa5bcd6

import Definitions.hex_df.hex_52.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_Weight
import Mathlib.Analysis.InnerProductSpace.TensorProduct
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Definitions.hex_de.hex_39.Def_ReciprocityTheory_ReductiveGroups_SymplecticTraces_WeylCharacters_SplitC

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset TensorProduct
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.TR ReciprocityTheory.ChartRestriction.TR.Weyl
open ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.S7 ReciprocityTheory.ChartRestriction.DS.HW
namespace ReciprocityTheory.ChartRestriction.TR.Weyl
theorem _root_.solution {M N : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
    [Module.Finite ℂ N] (x : M ⊗[ℂ] N) :
    x = ∑ i, TensorProduct.rid ℂ M (((Module.finBasis ℂ N).coord i).lTensor M x) ⊗ₜ
      (Module.finBasis ℂ N) i := by
  conv_lhs => rw [← (TensorProduct.equivFinsuppOfBasisRight (Module.finBasis ℂ N)).symm_apply_apply x]
  rw [TensorProduct.equivFinsuppOfBasisRight_symm_apply,
    Finsupp.sum_fintype _ _ (fun i => by simp)]
  simp_rw [TensorProduct.equivFinsuppOfBasisRight_apply]
end ReciprocityTheory.ChartRestriction.TR.Weyl
