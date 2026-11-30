-- Prove2me | solution 1 for Formalism.MainNotions.SelectionLemmas.Pf.thirty_two_Y_le_a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T23:18:59.351071+00:00
-- url     : https://prove2.me/submissions/fb804ec7-2be5-413a-a9ad-24af5e7875f9

import Definitions.hex_f3.hex_da.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_SumPosOfPer
import Definitions.hex_49.hex_ae.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_FrameZeroStrictMono
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_e9.hex_06.Thm_Formalism_MainNotions_SelectionLemmas_Pf_basics
import Theorems.hex_af.hex_74.Thm_Formalism_MainNotions_SelectionLemmas_Pf_l42b
import Theorems.hex_3c.hex_8c.Thm_Formalism_MainNotions_SelectionLemmas_Pf_reflection_mem_Glev_castSucc


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.SelectionLemmas.Pf
open Finset Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.G.Joints.StandardMonomialSpace
variable {p n' r K : ℕ} [NeZero n'] [NeZero r] [NeZero K] {X : Dat n' r}
namespace Formalism.MainNotions.SelectionLemmas.Pf
theorem _root_.solution (hX : X.Hyp p K) : 32 * X.Y ≤ X.a := by
  have B := basics hX
  refine le_trans ?_ (l42b hX 0 _ (reflection_mem_Glev_castSucc hX.valid 0))
  have h1 : (1 : ℝ) ≤ (p : ℝ) ^ (X.F.dist 0 (X.F.fr (0 - 1) 0) + X.Rj p K 0) := one_le_pow₀ B.p1.le
  have hk2 : (25 : ℝ) ≤ Dat.k (r := r) K ^ 2 := by nlinarith [B.k5]
  have hY0 : (0 : ℝ) < X.Y := by linarith [B.Y1]
  have h2 : 32 * X.Y ≤ 8 * X.Y * Dat.k (r := r) K ^ 2 := by nlinarith
  have h3 : 8 * X.Y * Dat.k (r := r) K ^ 2 ≤ 8 * X.Y * Dat.k (r := r) K ^ 2 * (X.Ns : ℝ) :=
    le_mul_of_one_le_right (by positivity) B.Ns1
  have h4 : 8 * X.Y * Dat.k (r := r) K ^ 2 * (X.Ns : ℝ) ≤
      8 * X.Y * Dat.k (r := r) K ^ 2 * (X.Ns : ℝ) * (p : ℝ) ^ (X.F.dist 0 (X.F.fr (0 - 1) 0) + X.Rj p K 0) :=
    le_mul_of_one_le_right (by have := B.Ns1; positivity) h1
  linarith
end Formalism.MainNotions.SelectionLemmas.Pf
