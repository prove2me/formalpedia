-- Prove2me | solution 2 for ReciprocityTheory.ChartRestriction.G.FreeQuotientRank.DescPf.galAct_tmul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T00:12:52.853818+00:00
-- url     : https://prove2.me/submissions/42b065b2-e490-4e92-86cd-dd4755589afe

import Definitions.hex_04.hex_0d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_Rationality_DescSt
import Definitions.hex_cd.hex_55.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_Rationality_DescPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FreeQuotientRank
open scoped TensorProduct
open ReciprocityTheory.ChartRestriction.G.FreeQuotientRank.DescPf
variable {K K₂ : Type*} [Field K] [Field K₂] [Algebra K K₂] {V : Type*} [AddCommGroup V]
  [Module K V]
theorem solution (σ : K₂ ≃ₐ[K] K₂) (x : K₂) (v : V) :
    galAct σ (x ⊗ₜ[K] v) = σ x ⊗ₜ[K] v := by 
  first | rfl | exact Iff.rfl | (ext; rfl)
