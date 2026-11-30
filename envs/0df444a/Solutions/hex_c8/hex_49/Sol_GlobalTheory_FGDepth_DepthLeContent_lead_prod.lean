-- Prove2me | solution 1 for GlobalTheory.FGDepth.DepthLeContent.lead_prod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T21:05:26.281986+00:00
-- url     : https://prove2.me/submissions/3ca1a15a-f24e-4435-a488-fd5d426e9843

import Mathlib
import Definitions.hex_4e.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_PeriodValuationTheory
import Definitions.hex_7b.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_WtSubOneLe
import Definitions.hex_53.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsSatFrame
import Definitions.hex_35.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_EqZeroOrSingleOfDegreeLtTwo
import Definitions.hex_13.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalGroupExpTwoSidedInverseUniqueStatement
import Definitions.hex_3b.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameDualStatement
import Definitions.hex_8b.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentialOperatorDepthLeDividedPowerContent
import Theorems.hex_3e.hex_a0.Thm_GlobalTheory_FormalSeries_jacobian_X
import Theorems.hex_3d.hex_4e.Thm_GlobalTheory_FormalSeries_jacobian_apply
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm
import Theorems.hex_ca.hex_71.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_trans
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
open GlobalTheory GlobalTheory.FGDepth GlobalTheory.FGDepth.DepthLeContent
noncomputable section
variable {S τ : Type} [CommRing S]
namespace GlobalTheory.FGDepth.DepthLeContent
theorem _root_.solution (Y : τ → MvPowerSeries τ S) (hY : ∀ s, 2 ≤ (Y s - X s).order) (α : τ →₀ ℕ) :
    ((α.degree + 1 : ℕ) : ℕ∞) ≤ ((α.prod fun s k => Y s ^ k) - monomial α 1).order := by
  classical
  have hc : ∀ s, Near 2 1 (Y s) (X s) := fun s => by
    have hX : (1 : ℕ∞) ≤ (X s : MvPowerSeries τ S).order :=
      one_le_order_iff_constCoeff_eq_zero.mpr (by simp)
    refine ⟨?_, hX, ?_⟩
    · have : Y s = (Y s - X s) + X s := by ring
      rw [this]
      exact le_trans (le_min ((by norm_num : (1 : ℕ∞) ≤ 2).trans (hY s)) hX) min_order_le_add
    · have := add_le_add (hY s) (le_refl (1 : ℕ∞))
      push_cast
      exact this
  have h := (Near.prod hc α).2.2
  have hm : (α.prod fun s e => (X s : MvPowerSeries τ S) ^ e) = monomial α 1 := by
    have := subst_monomial (R := S) (HasSubst.X (S := S) (σ := τ)) α (1 : S)
    rw [subst_self] at this
    simpa using this.symm
  rw [hm] at h
  have h2 : ((α.degree + 1 : ℕ) : ℕ∞) + 1 = ((2 + α.degree : ℕ) : ℕ∞) := by
    push_cast; ring
  exact (ENat.add_le_add_iff_right (by simp)).mp (h2.le.trans h)
end GlobalTheory.FGDepth.DepthLeContent
