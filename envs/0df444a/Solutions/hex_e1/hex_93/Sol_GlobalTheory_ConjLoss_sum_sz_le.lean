-- Prove2me | solution 1 for GlobalTheory.ConjLoss.sum_sz_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T00:21:51.295256+00:00
-- url     : https://prove2.me/submissions/0941e781-4b1b-4cb9-8e46-efb9afdeca26

import Mathlib
import Definitions.hex_0f.hex_63.Def_Formalism_SharpRestriction_Divisibility_LocalQuadraticParts
import Definitions.hex_ec.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_WeilJacquetShalikaLaw
import Definitions.hex_58.hex_ea.Def_Formalism_SharpRestriction_GlobalSchurBounds_MainIn
import Definitions.hex_fd.hex_0b.Def_Formalism_QuotientMetricDivisors_FinalW
import Definitions.hex_c7.hex_57.Def_Formalism_QuotientMetricDivisors_SixthReductionExplicit
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_e0.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_OneLeLetterBlockLength
import Definitions.hex_12.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumPadicLogLe
import Theorems.hex_a5.hex_1f.Thm_GlobalTheory_ConjLoss_exists_over
import Theorems.hex_fa.hex_2a.Thm_GlobalTheory_ConjLoss_logWeight_nonneg
import Theorems.hex_98.hex_38.Thm_Formalism_BasicNotions_factEtaMean


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions NumberField Classical
noncomputable section
open GlobalTheory GlobalTheory.ConjLoss
namespace GlobalTheory.ConjLoss
theorem _root_.solution (D : D7) (S : Finset D.what₂.places.Pl) (g : ℕ → ℝ) :
    ∑ w ∈ S, |SizeData₂.sz w (g (D.what₂.places.resChar w))| ≤
      ∑ p ∈ S.image D.what₂.places.resChar, 2 * (Real.log p * |g p|) := by
  rw [← Finset.sum_fiberwise_of_maps_to (fun w hw => Finset.mem_image_of_mem D.what₂.places.resChar hw)]
  refine Finset.sum_le_sum fun p hp => ?_
  obtain ⟨w0, -, rfl⟩ := Finset.mem_image.1 hp
  have hpp := D.what₂.places.resChar_prime w0
  obtain ⟨T, hT⟩ := exists_over D _ hpp
  have h0 : ∀ w : D.what₂.places.Pl, 0 ≤ SizeData₂.lwP w * (D.what₂.places.ramIdx w : ℝ) :=
    fun w => mul_nonneg (logWeight_nonneg w) (Nat.cast_nonneg _)
  calc ∑ w ∈ S.filter (fun w => D.what₂.places.resChar w = D.what₂.places.resChar w0),
        |SizeData₂.sz w (g (D.what₂.places.resChar w))|
      = ∑ w ∈ S.filter (fun w => D.what₂.places.resChar w = D.what₂.places.resChar w0),
        2 * |g (D.what₂.places.resChar w0)| * (SizeData₂.lwP w * (D.what₂.places.ramIdx w : ℝ)) := by
        refine Finset.sum_congr rfl fun w hw => ?_
        rw [(Finset.mem_filter.1 hw).2]
        have e : SizeData₂.sz w (g (D.what₂.places.resChar w0)) =
          2 * g (D.what₂.places.resChar w0) * (SizeData₂.lwP w * (D.what₂.places.ramIdx w : ℝ)) := by
          unfold SizeData₂.sz; ring
        rw [e, abs_mul, abs_mul, abs_two, abs_of_nonneg (h0 w)]
    _ ≤ ∑ w ∈ T, 2 * |g (D.what₂.places.resChar w0)| * (SizeData₂.lwP w * (D.what₂.places.ramIdx w : ℝ)) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun w hw => (hT w).2 (Finset.mem_filter.1 hw).2) ?_
        intro w _ _
        exact mul_nonneg (by positivity) (h0 w)
    _ = _ := by
        rw [← Finset.mul_sum]
        have := factEtaMean D _ hpp T hT
        unfold SizeData₂.lwP
        rw [this]
        ring
end GlobalTheory.ConjLoss
