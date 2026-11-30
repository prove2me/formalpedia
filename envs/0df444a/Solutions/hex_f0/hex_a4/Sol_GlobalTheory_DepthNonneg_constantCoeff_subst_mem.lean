-- Prove2me | solution 1 for GlobalTheory.DepthNonneg.constantCoeff_subst_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T20:48:11.92806+00:00
-- url     : https://prove2.me/submissions/60d87a52-a33d-49d8-b98d-b0afad67b581

import Mathlib
import Definitions.hex_4e.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_PeriodValuationTheory
import Definitions.hex_7b.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_WtSubOneLe
import Definitions.hex_53.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsSatFrame
import Definitions.hex_ba.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsExpEqOfSubstLg
import Definitions.hex_32.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegralInvariantDerivationLogStatement
import Definitions.hex_d2.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DepthNonnegIntegralOperatorIntegralVectors
import Theorems.hex_3e.hex_a0.Thm_GlobalTheory_FormalSeries_jacobian_X
import Theorems.hex_3d.hex_4e.Thm_GlobalTheory_FormalSeries_jacobian_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.FormalSeries.jacobian_X
attribute [local simp] GlobalTheory.FormalSeries.jacobian_apply



set_option autoImplicit false
open MvPowerSeries ReciprocityTheory.PGsh ReciprocityTheory.ChartRestriction.G.Sh GlobalTheory.FGDepth
open GlobalTheory GlobalTheory.DepthNonneg
noncomputable section
variable {C : Type} [Field C] {v : AddValuation C (WithTop ℝ)}
namespace GlobalTheory.DepthNonneg
theorem _root_.solution {σ τ : Type} {a : σ → MvPowerSeries τ C} (hS : HasSubst a)
    (ha : ∀ s, constantCoeff (a s) ∈ intSub v) {f : MvPowerSeries σ C} (hf : MvIsInt v f) :
    constantCoeff (subst a f) ∈ intSub v := by
  rw [constantCoeff_subst hS]
  refine finsum_induction (· ∈ intSub v) (Subring.zero_mem _)
    (fun x y hx hy => Subring.add_mem _ hx hy) (fun d => ?_)
  simp only [smul_eq_mul]
  refine Subring.mul_mem _ (hf d) ?_
  rw [map_finsuppProd]
  exact Subring.prod_mem _ fun s _ => by show constantCoeff (a s ^ d s) ∈ _; rw [map_pow]; exact Subring.pow_mem _ (ha s) _
end GlobalTheory.DepthNonneg
