-- Prove2me | solution 1 for GlobalTheory.FGDepth.InertBound.coeff_subst_typical
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T13:19:48.605306+00:00
-- url     : https://prove2.me/submissions/c8180461-de94-4d48-83d6-a529e9ee93f5

import Mathlib
import Definitions.hex_4e.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_PeriodValuationTheory
import Definitions.hex_7b.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_WtSubOneLe
import Definitions.hex_7c.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_PtBasisMapGood
import Definitions.hex_53.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsSatFrame
import Definitions.hex_ba.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsExpEqOfSubstLg
import Definitions.hex_aa.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_TypicalBasisCoordinates
import Definitions.hex_cb.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ChainLemmaMultivariatePowerSeriesCoordinateForm
import Definitions.hex_71.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalGroupDeterminantPowDepthBasisChangeInvariaStatement
import Definitions.hex_80.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentialOperatorDepthIntegralCoordinatesStatement
import Definitions.hex_a0.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeFormalGroupDeterminantPowDepthOfRadiiStatement
import Definitions.hex_00.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTypicalCurveBasisAdaptedToSaturatedFrameStatement
import Definitions.hex_cd.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrdGeExpOfLogSumTwoRadiiStatement
import Definitions.hex_c4.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContentLeDetDepthAdd
import Theorems.hex_be.hex_99.Thm_GlobalTheory_ChainCoord_coeff_pow_eq_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries ReciprocityTheory.PGsh ReciprocityTheory.ChartRestriction.G.Sh GlobalTheory.FGDepth
open GlobalTheory GlobalTheory.FGDepth GlobalTheory.FGDepth.InertBound
noncomputable section
variable {C : Type} [Field C] {v : AddValuation C (WithTop ℝ)}
namespace GlobalTheory.FGDepth.InertBound
theorem _root_.solution {M p : ℕ} (hp : 2 ≤ p) (f : PowerSeries C)
    (hf : ∀ m, (∀ n, m ≠ p ^ n) → PowerSeries.coeff m f = 0)
    (s : MvPowerSeries (Fin M) C) (hs : constantCoeff s = 0) (α : Fin M →₀ ℕ) :
    coeff α (PowerSeries.subst s f) = ∑ n ∈ Finset.range (Finsupp.degree α + 1),
      PowerSeries.coeff (p ^ n) f * coeff α (s ^ (p ^ n)) := by
  classical
  rw [PowerSeries.coeff_subst (PowerSeries.HasSubst.of_constantCoeff_zero hs),
    finsum_eq_sum_of_support_subset
      (s := (Finset.range (Finsupp.degree α + 1)).image fun n => p ^ n),
    Finset.sum_image fun x _ y _ hxy => Nat.pow_right_injective hp hxy]
  · rfl
  · intro m hm
    rw [Function.mem_support, smul_eq_mul] at hm
    obtain ⟨n, rfl⟩ : ∃ n, m = p ^ n := by
      by_contra hne
      exact hm (by rw [hf m (fun n e => hne ⟨n, e⟩), zero_mul])
    have hle : p ^ n ≤ Finsupp.degree α := by
      by_contra hlt
      exact hm (by rw [GlobalTheory.ChainCoord.coeff_pow_eq_zero hs α (not_le.1 hlt), mul_zero])
    have hn : n < p ^ n := Nat.lt_pow_self hp
    exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨n, Finset.mem_range.2 (by omega), rfl⟩)
end GlobalTheory.FGDepth.InertBound
