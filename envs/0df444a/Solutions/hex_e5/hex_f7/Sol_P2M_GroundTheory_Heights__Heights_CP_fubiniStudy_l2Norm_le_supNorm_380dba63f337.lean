-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_CP_fubiniStudy_l2Norm_le_supNorm_380dba63f337
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:39:42.362337+00:00
-- url     : https://prove2.me/submissions/a035eaab-4e1f-4840-a9a8-7d17a0a71ed3

import Mathlib
import Definitions.hex_cb.hex_c4.Def_GroundTheory_HeightsAndTheta_Heights_FubiniStudyIntegral
import Definitions.hex_c4.hex_a1.Def_GroundTheory_HeightsAndTheta_Heights_FubiniStudyChern
import Definitions.hex_63.hex_9d.Def_GroundTheory_HeightsAndTheta_Heights_FubiniStudy
import Theorems.hex_86.hex_d3.Thm_P2M_GroundTheory_Heights__Heights_CP_fsNormPoly_nonneg_2b93670d7230
import Theorems.hex_35.hex_ff.Thm_P2M_GroundTheory_Heights__Heights_CP_fsNormPoly_le_supNorm_5e327f6ee7e3
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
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



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open scoped LinearAlgebra.Projectivization ContDiff
open MeasureTheory Topology Set MvPolynomial
noncomputable section
variable {N : ℕ}
open GroundTheory.Heights₂.Heights.CP
namespace GroundTheory.Heights₂.Heights.CP
theorem _root_.solution {n : ℕ} {P : MvPolynomial (Fin (N + 1)) ℂ} (hP : P.IsHomogeneous n) :
    l2Norm (N := N) n P ≤ supNorm n P := by
  have hs : 0 ≤ supNorm (N := N) n P := (fsNormPoly_nonneg n P (Classical.arbitrary _)).trans
    (fsNormPoly_le_supNorm hP _)
  rw [l2Norm, Real.sqrt_le_left hs]
  have hb : ∀ x : CP N, fsNormPoly n P x ^ 2 ≤ supNorm n P ^ 2 := fun x =>
    pow_le_pow_left₀ (fsNormPoly_nonneg _ _ _) (fsNormPoly_le_supNorm hP x) 2
  calc sectionL2NormSq n P ≤ ∫ _ : CP N, supNorm n P ^ 2 ∂fsMeasure N := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => sq_nonneg _)
          (integrable_const _) (Filter.Eventually.of_forall hb)
    _ = supNorm n P ^ 2 := by simp
end GroundTheory.Heights₂.Heights.CP
