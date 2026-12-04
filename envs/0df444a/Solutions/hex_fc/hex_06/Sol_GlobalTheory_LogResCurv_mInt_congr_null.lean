-- Prove2me | solution 1 for GlobalTheory.LogResCurv.mInt_congr_null
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T10:07:17.499943+00:00
-- url     : https://prove2.me/submissions/9d48726c-4512-48b4-80e7-d4d4545f6754

import Mathlib
import Definitions.hex_ba.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AnalyticLogResolution
import Definitions.hex_43.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffAtOfIsPotential
import Definitions.hex_1c.hex_8d.Def_ReciprocityTheory_AnalyticForms_LeviForms_TailBoundA
import Definitions.hex_ca.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MixedIntegralTailBoundExists
import Definitions.hex_8a.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PshPullbackHolomorphic
import Definitions.hex_86.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SectionPullbackHolomorphic
import Definitions.hex_00.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectiveAtlasPositivePotential
import Definitions.hex_3b.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsBdPullbackBoundary
import Definitions.hex_df.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundarySectionPullbackBound
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.IndefiniteRowSideFullHecke.BoundaryPolynomialFunctions GlobalTheory.LogResInt
open ReciprocityTheory.AnForm.P GlobalTheory.Mean4O
open scoped ENNReal
open GlobalTheory GlobalTheory.LogResCurv
noncomputable section
variable {e : ℕ} {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
namespace GlobalTheory.LogResCurv
theorem _root_.solution (B : FinHolAtlas e Y) (Φ : Fin e → LocPot Y) (Z : Set Y)
    (hZ : ∀ j, volume ((B.chart j).target ∩ (B.chart j).symm ⁻¹' Z) = 0) (g g' : Y → ℝ)
    (h : ∀ x, x ∉ Z → g x = g' x) : mInt B Φ g = mInt B Φ g' := by
  unfold mInt integralWith
  split_ifs with hP
  · refine Finset.sum_congr rfl fun j _ => ?_
    refine setIntegral_congr_ae (B.chart j).open_target.measurableSet ?_
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 (hZ j)] with y hy hyt
    have hz : (B.chart j).symm y ∉ Z := fun h' => hy ⟨hyt, h'⟩
    rw [h _ hz]
  · rfl
end GlobalTheory.LogResCurv
