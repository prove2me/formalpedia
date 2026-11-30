-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_ChowHeightRecQ_chowHtAt_C_3fc881cfbf25
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T19:24:06.998331+00:00
-- url     : https://prove2.me/submissions/a8258697-17a7-41a3-bd1e-211ffbf64d8c

import Mathlib
import Definitions.hex_0c.hex_49.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PRecQOfRecursion
import Definitions.hex_90.hex_35.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PRecursion
import Definitions.hex_f1.hex_5a.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_ContinuousHermNormGroup
import Definitions.hex_fa.hex_29.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PBaseChangeAvoid
import Definitions.hex_3e.hex_22.Def_GroundTheory_HeightsAndTheta_Heights_VerticalDivisors_Imports
import Definitions.hex_44.hex_95.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PChowHeightRecQ
import Theorems.hex_62.hex_48.Thm_P2M_GroundTheory_Heights__Heights_finsum_log_adicAbv_f04fbb456bfa
import Theorems.hex_e8.hex_df.Thm_P2M_GroundTheory_Heights__Heights_gaussNorm_C_3de71e041495
import Theorems.hex_d6.hex_08.Thm_P2M_GroundTheory_Heights__Heights_mahler_C_02c18ff6a9ea
import Theorems.hex_d0.hex_c4.Thm_P2M_GroundTheory_Heights__Heights_sum_log_norm_embeddings_2fdebfa8404c


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
noncomputable section
open GroundTheory.Heights₂.Heights.ChowHeightRecQ
open MvPolynomial NumberField
open ReciprocityTheory.ChartRestriction.G.Geo (MRing PBlk IsArithVar IsHorizontal divSupp multAt geoNum charOf arInt)
variable {n : ℕ}
namespace GroundTheory.Heights₂.Heights.ChowHeightRecQ
theorem _root_.solution (h : HermNorm n) (k : ℕ) {c : ℚ} (hc : c ≠ 0) :
    chowHtAt h k 0 (C c : MvPolynomial (Fin k × Fin n) ℚ) = 0 := by
  have h1 := sum_log_norm_embeddings (K := ℚ) hc
  rw [Fintype.sum_subsingleton _ (Rat.castHom ℂ)] at h1
  unfold chowHtAt
  rw [map_C, mahler_C]
  simp only [gaussNorm_C, Nat.cast_zero, mul_zero, zero_mul, zero_div, add_zero,
    finsum_log_adicAbv hc, h1, neg_add_cancel]
end GroundTheory.Heights₂.Heights.ChowHeightRecQ
