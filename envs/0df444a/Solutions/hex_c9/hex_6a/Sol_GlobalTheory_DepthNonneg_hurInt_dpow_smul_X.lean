-- Prove2me | solution 1 for GlobalTheory.DepthNonneg.hurInt_dpow_smul_X
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T20:48:16.542047+00:00
-- url     : https://prove2.me/submissions/53e42d95-aa5d-4553-9673-2830a1f22cc1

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
variable [CharZero C]
namespace GlobalTheory.DepthNonneg
theorem _root_.solution {σ : Type} [Fintype σ] {c : C} (hc : c ∈ intSub v) (a : σ) (n : ℕ) :
    HurInt v (dpow n (c • (X a : MvPowerSeries σ C))) := by
  classical
  intro α
  rw [dpow, smul_eq_C_mul, mul_pow, ← map_pow, ← mul_assoc, ← map_mul, coeff_C_mul, coeff_X_pow]
  split_ifs with h
  · subst h
    have hm : (mfact (Finsupp.single a n) : C) = n.factorial := by
      simp [mfact, Finsupp.prod_single_index]
    rw [hm, mul_one, ← mul_assoc,
      mul_inv_cancel₀ (by exact_mod_cast n.factorial_ne_zero), one_mul]
    exact Subring.pow_mem _ hc n
  · simp
end GlobalTheory.DepthNonneg
