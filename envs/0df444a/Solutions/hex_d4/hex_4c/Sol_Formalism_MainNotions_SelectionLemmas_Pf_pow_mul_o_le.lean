-- Prove2me | solution 1 for Formalism.MainNotions.SelectionLemmas.Pf.pow_mul_o_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T21:49:44.378171+00:00
-- url     : https://prove2.me/submissions/a5ba1354-eb5c-44a2-9725-8b05b01f74dc

import Definitions.hex_c5.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_NonemptyDvrSettingOfStandard
import Definitions.hex_96.hex_b3.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_StrictMonoIntExists
import Theorems.hex_19.hex_dc.Thm_Formalism_MainNotions_SelectionLemmas_Pf_k_pos

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open Formalism Formalism.MainNotions Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.SelectionLemmas.Pf
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas
variable {n' r : ℕ} [NeZero n'] (X : Dat n' r) (p K : ℕ)
namespace Formalism.MainNotions.SelectionLemmas.Pf
theorem _root_.solution (hp : 0 < p) (hr : 0 < r) (ha : 0 ≤ X.a) (j x : ℤ) :
    (p : ℝ) ^ X.F.dist j x * X.o p K j x ≤ B1 X p K := by
  unfold Dat.o B1
  have hp' : (0:ℝ) < p := by exact_mod_cast hp
  have hpd : (0:ℝ) < (p:ℝ) ^ X.F.dist j x := pow_pos hp' _
  have hk := (k_pos K hr).ne'
  have hz : (p:ℝ) ^ X.F.dist j x * (p:ℝ) ^ (-((X.L₁:ℤ) + (X.F.dist j x : ℤ))) = (p:ℝ) ^ (-(X.L₁:ℤ)) := by
    rw [← zpow_natCast, ← zpow_add₀ hp'.ne']
    congr 1
    ring
  have h1 : (p:ℝ) ^ X.F.dist j x * (X.La * X.a / (↑p * Dat.k (r := r) K * ↑p ^ X.F.dist j x)) = X.La * X.a / (↑p * Dat.k (r := r) K) := by
    field_simp
  have hc : (if Even x then (10:ℝ) else 1) ≤ 10 := by split_ifs <;> norm_num
  have hpL : (0:ℝ) ≤ (p:ℝ) ^ (-(X.L₁:ℤ)) := by positivity
  rw [mul_add, h1]
  have h2 : (p:ℝ) ^ X.F.dist j x * ((if Even x then (10:ℝ) else 1) * X.a * (p:ℝ) ^ (-((X.L₁:ℤ) + (X.F.dist j x : ℤ)))) = (if Even x then (10:ℝ) else 1) * X.a * (p:ℝ) ^ (-(X.L₁:ℤ)) := by
    rw [← hz]
    ring
  rw [h2]
  have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc ha) hpL
  linarith
end Formalism.MainNotions.SelectionLemmas.Pf
