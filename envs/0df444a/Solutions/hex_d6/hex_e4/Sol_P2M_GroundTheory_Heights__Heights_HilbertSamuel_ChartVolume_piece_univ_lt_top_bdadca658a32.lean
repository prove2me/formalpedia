-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartVolume_piece_univ_lt_top_bdadca658a32
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T11:25:57.143921+00:00
-- url     : https://prove2.me/submissions/c95301ad-b199-4e0e-a6ae-6269f91dbf33

import Mathlib
import Definitions.hex_be.hex_1c.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_IsPotentialOfFun
import Definitions.hex_8a.hex_bd.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_LintegralImageEqLintegralNormSqDetMul
import Definitions.hex_8a.hex_84.Def_GroundTheory_HeightsAndTheta_Heights_LocalDensities_PChartPartitionExists
import Definitions.hex_b6.hex_a4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_ArithRes
import Definitions.hex_47.hex_0f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_SmoothChartVolume
import Theorems.hex_68.hex_75.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartVolume_piece_apply_4f4b450ac548
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel GroundTheory.Heights₂.Heights.HilbertSamuel.ChartVolume
open MeasureTheory Set Filter Topology ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.A
open scoped ContDiff
noncomputable section
variable {e : ℕ} {X : Type} [TopologicalSpace X]
variable [MeasurableSpace X] [BorelSpace X]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.ChartVolume
theorem _root_.solution (A : FinHolAtlas e X) (ψ : ChartPartition A) [CompactSpace X]
    (i : Fin A.n) : piece A ψ i univ < ⊤ := by
  have hT : IsCompact (tsupport (ψ.χ i)) := (isClosed_tsupport _).isCompact
  have hK : IsCompact (A.chart i '' tsupport (ψ.χ i)) :=
    hT.image_of_continuousOn ((A.chart i).continuousOn.mono (ψ.tsupport_subset i))
  have hKm : MeasurableSet (A.chart i '' tsupport (ψ.χ i)) := hK.isClosed.measurableSet
  rw [piece_apply A ψ i MeasurableSet.univ, preimage_univ, inter_univ]
  calc ∫⁻ z in (A.chart i).target, ENNReal.ofReal (ψ.χ i ((A.chart i).symm z))
      ≤ ∫⁻ z in (A.chart i).target, (A.chart i '' tsupport (ψ.χ i)).indicator 1 z := by
        refine setLIntegral_mono (measurable_one.indicator hKm) fun z hz => ?_
        by_cases h0 : ψ.χ i ((A.chart i).symm z) = 0
        · simp [h0]
        · have hmem : z ∈ A.chart i '' tsupport (ψ.χ i) :=
            ⟨(A.chart i).symm z, subset_tsupport _ (Function.mem_support.mpr h0),
              (A.chart i).right_inv hz⟩
          rw [indicator_of_mem hmem, Pi.one_apply, ← ENNReal.ofReal_one]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [← ψ.sum_eq_one ((A.chart i).symm z)]
          exact Finset.single_le_sum (fun k _ => ψ.nonneg k _) (Finset.mem_univ i)
    _ ≤ ∫⁻ z, (A.chart i '' tsupport (ψ.χ i)).indicator 1 z := setLIntegral_le_lintegral _ _
    _ = volume (A.chart i '' tsupport (ψ.χ i)) := lintegral_indicator_one hKm
    _ < ⊤ := hK.measure_lt_top
end GroundTheory.Heights₂.Heights.HilbertSamuel.ChartVolume
