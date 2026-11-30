-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Inter_ArithmeticIntersectionIntegral_proof_f9409fa74240
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T19:33:10.526397+00:00
-- url     : https://prove2.me/submissions/d61fb137-b01d-485f-8b85-b034abb3f83a

import Mathlib
import Definitions.hex_4d.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterFib
import Definitions.hex_0f.hex_33.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridgeA
import Definitions.hex_ed.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRedF
import Definitions.hex_65.hex_41.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_IsFieldIntersectionNoBlockFam
import Definitions.hex_bb.hex_2d.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_ImportsFurtherBis
import Definitions.hex_81.hex_ac.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PtsIntegralLogNormRat
import Theorems.hex_ee.hex_54.Thm_P2M_GroundTheory_Heights__Heights_Inter_ArithmeticIntersectionIntegral_ptsIntegral_logNormRat_c623369832a9
import Theorems.hex_6c.hex_65.Thm_P2M_GroundTheory_Heights__Heights_Inter_ArithmeticIntersectionIntegral_isSmoothHerm_pull_5a64331131e6
import Theorems.hex_94.hex_68.Thm_P2M_GroundTheory_Heights__Heights_Inter_ArithmeticIntersectionIntegral_isPullHerm_tensor_86de3b803209
import Theorems.hex_be.hex_5e.Thm_P2M_GroundTheory_Heights__Heights_Inter_ArithmeticIntersectionIntegral_isMultiHomog_rename_f5aaf99b3a76
import Theorems.hex_ff.hex_39.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Inter_isPullHerm_pullHerm_924295e2684a
import Theorems.hex_ee.hex_d5.Thm_ReciprocityTheory_ChartRestriction_G_Geo_isSmoothHerm_sqMetric
import Theorems.hex_c8.hex_01.Thm_ReciprocityTheory_ChartRestriction_G_Geo_isSmoothHerm_tensor


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Inter
open MvPolynomial MeasureTheory ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2
  ReciprocityTheory.ChartRestriction.G.AI.I4
open ArithmeticIntersectionIntegral
namespace GroundTheory.Heights₂.Heights.Inter
namespace ArithmeticIntersectionIntegral
theorem _root_.solution (hInt : PtsIntegrableStatement) (hSec : IntersectionWithSection.Statement) : ArithmeticIntersectionIntegral.Statement := by
  intro K _ ι _ K' _ ι' _ κ v P' n G J L L' A A' f g hv hP' hP hJ hL hLL' hA hAA' hfg
  obtain ⟨α, β, hf, hg, hfP, hgP, hαβ⟩ := hfg
  have hB : IsSmoothHerm (HermLine.sqMetric (ι := ι) β) := isSmoothHerm_sqMetric β
  have hBB' := IndefiniteRowSideFullHecke.Inter.isPullHerm_pullHerm hv (HermLine.sqMetric (ι := ι) β)
  have hB' := isSmoothHerm_pull hv hB hBB'
  have hA' := isSmoothHerm_pull hv hA hAA'
  have hL' : ∀ j, IsSmoothHerm (L' j) := fun j => isSmoothHerm_pull hv (hL j) (hLL' j)
  have hfs : IsSectionOn (imageZ v P') (A.tensor (HermLine.sqMetric β)) f := by
    refine ⟨α, fun k => ?_, hf, hfP⟩
    show A.a k + (β k : ℤ) = α k
    rw [← hαβ k]
    ring
  have hgs : IsSectionOn (imageZ v P') (HermLine.sqMetric (ι := ι) β) g := ⟨β, fun k => rfl, hg, hgP⟩
  have hfs' : IsSectionOn P' (A'.tensor (IndefiniteRowSideFullHecke.Inter.pullHerm hv (HermLine.sqMetric β))) (rename v f) := by
    refine ⟨Function.extend κ α 0, fun k' => ?_, isMultiHomog_rename hv hf,
      fun h => hfP (Ideal.mem_comap.mpr h)⟩
    show A'.a k' + pullDeg κ (fun k => (β k : ℤ)) k' = _
    rw [hAA'.1, pullDeg, pullDeg]
    by_cases h : ∃ k, κ k = k'
    · obtain ⟨k, rfl⟩ := h
      rw [hv.1.extend_apply, hv.1.extend_apply, hv.1.extend_apply, ← hαβ k]
      ring
    · rw [Function.extend_apply' _ _ _ h, Function.extend_apply' _ _ _ h, Function.extend_apply' _ _ _ h]
      simp
  have hgs' : IsSectionOn P' (IndefiniteRowSideFullHecke.Inter.pullHerm hv (HermLine.sqMetric (ι := ι) β)) (rename v g) := by
    refine ⟨Function.extend κ β 0, fun k' => ?_, isMultiHomog_rename hv hg,
      fun h => hgP (Ideal.mem_comap.mpr h)⟩
    show pullDeg κ (fun k => (β k : ℤ)) k' = _
    rw [pullDeg]
    by_cases h : ∃ k, κ k = k'
    · obtain ⟨k, rfl⟩ := h
      rw [hv.1.extend_apply, hv.1.extend_apply]
    · rw [Function.extend_apply' _ _ _ h, Function.extend_apply' _ _ _ h]
      simp
  rw [ptsIntegral_logNormRat hInt hP' hL' hA' hB' hfs' hgs', ptsIntegral_logNormRat hInt hP hL hA hB hfs hgs,
    hSec K ι K' ι' κ v P' n G J L L' _ _ f hv hP' hP hJ hL hLL' (isSmoothHerm_tensor hA hB)
      (isPullHerm_tensor hAA' hBB') hfs,
    hSec K ι K' ι' κ v P' n G J L L' _ _ g hv hP' hP hJ hL hLL' hB hBB' hgs, mul_sub]
end ArithmeticIntersectionIntegral
end GroundTheory.Heights₂.Heights.Inter
