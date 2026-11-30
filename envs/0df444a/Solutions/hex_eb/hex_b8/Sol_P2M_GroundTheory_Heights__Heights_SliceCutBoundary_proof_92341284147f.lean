-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_SliceCutBoundary_proof_92341284147f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:47:45.054796+00:00
-- url     : https://prove2.me/submissions/9ea29053-fa25-4ea0-bc98-47c293def492

import Mathlib
import Definitions.hex_16.hex_9c.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceCutBoundary
import Definitions.hex_f6.hex_6f.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceBoundaryBound
import Definitions.hex_fd.hex_f6.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceCutDecay
import Definitions.hex_df.hex_44.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSliceCutBoundary
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_2b.hex_c0.Thm_P2M_GroundTheory_Heights__Heights_SliceCut_contDiff_7cec4fd39f55
import Theorems.hex_80.hex_69.Thm_P2M_GroundTheory_Heights__Heights_SliceCut_hasCompactSupport_bc9ece2fd11b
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



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial MeasureTheory Filter Topology Matrix ComplexSets
open scoped ContDiff
namespace GroundTheory.Heights₂.Heights
namespace SliceCutBoundary
theorem _root_.solution (hB : SliceBoundaryBound.Statement) (hD : SliceCutDecay.Statement) :
    SliceCutBoundary.Statement := by
  intro n e h W g ℓ A F G hW hg hℓ hA hF0 hG0 hF hG
  obtain ⟨C, hC0, hC⟩ := hB n e h W g ℓ A F G hW hg hℓ hA hF0 hG0 hF hG
  obtain ⟨D, hDk⟩ := hD n e h W g ℓ A hW hg hℓ hA
  have h1 : Tendsto (fun k : ℕ => D / ((k : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hlim : Tendsto (fun k : ℕ => C * (D / ((k : ℝ) + 1) + Real.sqrt (D / ((k : ℝ) + 1)))) atTop
      (𝓝 0) := by
    simpa using (h1.add h1.sqrt).const_mul C
  refine squeeze_zero_norm (fun k => ?_) hlim
  rw [Real.norm_eq_abs]
  refine (hC _ (SliceCut.contDiff h k) (SliceCut.hasCompactSupport h k)).trans ?_
  obtain ⟨hm, he⟩ := hDk k
  gcongr
end SliceCutBoundary
end GroundTheory.Heights₂.Heights
