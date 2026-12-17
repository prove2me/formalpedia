-- Prove2me | solution 1 for GlobalTheory.HSAmp.EllCount.bf_sq_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T14:13:41.714479+00:00
-- url     : https://prove2.me/submissions/5cb4a4d7-1d89-44b1-9e53-92ddaaec1d74

import Mathlib
import Definitions.hex_46.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRatioOfWeight
import Definitions.hex_05.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VolumeEqLintegral
import Theorems.hex_df.hex_a1.Thm_GlobalTheory_HSAmp_EllCount_bf_nonneg
import Theorems.hex_22.hex_6e.Thm_GlobalTheory_HSAmp_EllCount_bf_expand
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open Filter Topology MeasureTheory GlobalTheory.HSAmp
open scoped ComplexOrder Matrix
open GlobalTheory GlobalTheory.HSAmp GlobalTheory.HSAmp.EllCount
variable {ι : Type} [Fintype ι]
namespace GlobalTheory.HSAmp.EllCount
theorem _root_.solution {A : Matrix ι ι ℝ} (hA : A.PosDef) (x y : ι → ℝ) : bf A x y ^ 2 ≤ bf A x x * bf A y y := by
  have h := discrim_le_zero (a := bf A y y) (b := 2 * bf A x y) (c := bf A x x) fun t => by
    rw [← bf_expand hA]; exact bf_nonneg hA _
  unfold discrim at h
  nlinarith
end GlobalTheory.HSAmp.EllCount
