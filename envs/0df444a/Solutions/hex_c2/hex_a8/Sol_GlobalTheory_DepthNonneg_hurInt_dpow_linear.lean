-- Prove2me | solution 1 for GlobalTheory.DepthNonneg.hurInt_dpow_linear
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T21:58:41.808706+00:00
-- url     : https://prove2.me/submissions/18d07115-c42e-467f-b800-54c281cbaf4f

import Mathlib
import Definitions.hex_4e.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_PeriodValuationTheory
import Definitions.hex_7b.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_WtSubOneLe
import Definitions.hex_53.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsSatFrame
import Definitions.hex_ba.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsExpEqOfSubstLg
import Definitions.hex_32.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegralInvariantDerivationLogStatement
import Definitions.hex_d2.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DepthNonnegIntegralOperatorIntegralVectors
import Theorems.hex_54.hex_62.Thm_GlobalTheory_DepthNonneg_hurInt_zero
import Theorems.hex_ef.hex_e6.Thm_GlobalTheory_DepthNonneg_hurInt_one
import Theorems.hex_6b.hex_a3.Thm_GlobalTheory_DepthNonneg_hurInt_sum
import Theorems.hex_35.hex_22.Thm_GlobalTheory_DepthNonneg_hurInt_mul
import Theorems.hex_14.hex_50.Thm_GlobalTheory_DepthNonneg_dpow_add
import Theorems.hex_c9.hex_6a.Thm_GlobalTheory_DepthNonneg_hurInt_dpow_smul_X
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
theorem _root_.solution {σ ι : Type} [Fintype σ] (s : Finset ι) (c : ι → C)
    (hc : ∀ i, c i ∈ intSub v) (x : ι → σ) :
    ∀ n, HurInt v (dpow n (∑ i ∈ s, c i • (X (x i) : MvPowerSeries σ C))) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro n
    cases n with
    | zero => simpa [dpow] using (hurInt_one (v := v) (σ := σ))
    | succ n => simpa [dpow] using (hurInt_zero (v := v) (σ := σ))
  | insert i s hi ih =>
    intro n
    rw [Finset.sum_insert hi, dpow_add]
    exact hurInt_sum _ fun m _ => hurInt_mul (hurInt_dpow_smul_X (hc i) _ _) (ih _)
end GlobalTheory.DepthNonneg
