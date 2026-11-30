-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LowerBoundFree_FubiniLevi_levi_phi_pos_of_ne_2931bf089ab0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T02:26:30.954352+00:00
-- url     : https://prove2.me/submissions/60940c77-6d54-442f-a89c-626718896a95

import Mathlib
import Definitions.hex_aa.hex_46.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_CoordinateIdeals_FubiniLevi
import Definitions.hex_dc.hex_7d.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_CoordinateIdeals_FubiniLeviGen
import Theorems.hex_9f.hex_d5.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FubiniLevi_lagrange_sum_6d7fcf34a577
import Theorems.hex_b0.hex_aa.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FubiniLevi_sqSum_ne_zero_9eae24067974
import Theorems.hex_6d.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FubiniLevi_leviForm_phi_29693f206fdb
import Theorems.hex_48.hex_d7.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FubiniLevi_sqSum_nonneg_41101420cfdf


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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree GroundTheory.Heights₂.Heights.LowerBoundFree.FubiniLevi
open ReciprocityTheory.ChartRestriction.G.Geo
variable {J : Type} [Fintype J]
namespace GroundTheory.Heights₂.Heights.LowerBoundFree.FubiniLevi
theorem _root_.solution {z w : J → ℂ} (hz : ∃ i, z i ≠ 0)
    (hw : ∀ c : ℂ, w ≠ fun p => c * z p) : 0 < leviForm phi z w := by
  have hS := sqSum_ne_zero hz
  rw [leviForm_phi hS]
  have hnum : 0 < sqSum z * sqSum w - (reInner z w ^ 2 + reInner z (Complex.I • w) ^ 2) := by
    have h2 := lagrange_sum z w
    have hnn : 0 ≤ ∑ p, ∑ q, Complex.normSq (z p * w q - z q * w p) :=
      Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun q _ => Complex.normSq_nonneg _
    rcases hnn.lt_or_eq with hlt | heq
    · linarith
    · exfalso
      obtain ⟨i, hi⟩ := hz
      have hall : ∀ p q, Complex.normSq (z p * w q - z q * w p) = 0 := by
        intro p q
        have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun p _ => Finset.sum_nonneg fun q _ =>
          Complex.normSq_nonneg (z p * w q - z q * w p))).1 heq.symm p (Finset.mem_univ _)
        exact (Finset.sum_eq_zero_iff_of_nonneg (fun q _ => Complex.normSq_nonneg _)).1 h1 q
          (Finset.mem_univ _)
      apply hw (w i / z i)
      funext q
      have h := hall i q
      rw [Complex.normSq_eq_zero, sub_eq_zero] at h
      rw [div_mul_eq_mul_div, eq_div_iff hi]
      linear_combination h
  exact div_pos (by linarith) (by have := sqSum_nonneg z; positivity)
end GroundTheory.Heights₂.Heights.LowerBoundFree.FubiniLevi
