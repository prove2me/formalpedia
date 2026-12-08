-- Prove2me | solution 1 for Noba2018.Periodic.Bridges.classicalCandidateUnitSlope
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T20:31:36.793092+00:00
-- url     : https://prove2.me/submissions/70f8dfcf-8aff-40fc-8e89-7ff166597c67

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Theorems.hex_54.hex_14.Thm_AvramDividend_Classical_cstar_attained_of_pos_cstar_and_deriv_continuous
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
open MeasureTheory Set Filter AvramDividend.Classical Noba2018.Periodic
open scoped ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution (W : ℝ → ℝ)
    (hW0 : 0 ≤ W 0) (hW : ContinuousOn W (Ici 0))
    (hW1 : ContDiffOn ℝ 1 W (Ioi 0))
    (hD : ∀ t > 0, 0 < deriv W t) (h0 : 0 ≤ derivZeroPlus W)
    (hC : ContDiffOn ℝ 2 (vcstar W) (Ioi 0)) :
    0 ≤ vcstar W 0 ∧ ContinuousOn (vcstar W) (Ici 0) ∧ Monotone (vcstar W) ∧
      (∀ y < 0, vcstar W y = 0) ∧ (∀ y > 0, 1 ≤ deriv (vcstar W) y) := by
  let c := classicalBarrier W
  let w := vcstar W
  let a := divE (W c) (scaleDeriv W c)
  have hc : 0 ≤ c := ENNReal.toReal_nonneg
  have hwNeg (t : ℝ) (ht : t < 0) : w t = 0 := by
    change barrierValue W c t = 0
    simp [barrierValue,ht]
  have hwTop (t : ℝ) (ht : c ≤ t) : w t = t-c+a := by
    change barrierValue W c t = t-c+a
    rw [barrierValue,if_neg (not_lt_of_ge (hc.trans ht))]
    rcases ht.lt_or_eq with ht|ht
    · simp [if_neg (not_le_of_gt ht),a]
    · simp [← ht,a]
  have hD₁ : ∀ x > 0, DifferentiableAt ℝ w x := fun x hx =>
    (hC.contDiffAt (Ioi_mem_nhds hx)).differentiableAt (by norm_num)
  have hSlope (x : ℝ) (hx : 0 < x) : 1 ≤ deriv w x := by
    by_cases hxc : c ≤ x
    · have hA : HasDerivWithinAt (fun z : ℝ => z-c+a) 1 (Ici c) x :=
        (((hasDerivAt_id x).sub_const c).add_const a).hasDerivWithinAt
      have hh := hA.congr_of_mem (fun z hz => hwTop z hz) hxc
      have hxU : UniqueDiffWithinAt ℝ (Ici c) x := (uniqueDiffWithinAt_Ici x).mono (Ici_subset_Ici.mpr hxc)
      have hv : derivWithin w (Ici c) x = deriv w x :=
        (hD₁ x hx).hasDerivAt.hasDerivWithinAt.derivWithin hxU
      rw [← hv,hh.derivWithin hxU]
    · have hlt : x < c := lt_of_not_ge hxc
      have hp : 0 < c := hx.trans hlt
      have he : (cstarSet W).Nonempty := by
        by_contra hn
        have hcz : c = 0 := by
          change (cstar W).toReal = 0
          rw [cstar,if_neg hn]
          split <;> simp
        exact hp.ne' hcz
      obtain ⟨z,hz⟩ := he
      have hm := cstar_attained_of_pos_cstar_and_deriv_continuous W z hz hp
        (hW1.continuousOn_deriv_of_isOpen isOpen_Ioi le_rfl)
      have hd := hD c hp
      have H := ((hW1.differentiableOn_one x hx).differentiableAt (Ioi_mem_nhds hx)).hasDerivAt
      have HV : HasDerivAt w (deriv W x / deriv W c) x := by
        apply (H.div_const (deriv W c)).congr_of_eventuallyEq
        filter_upwards [Ioo_mem_nhds hx hlt] with z hz
        change barrierValue W c z = W z / deriv W c
        simp [barrierValue,not_lt_of_ge hz.1.le,hz.2.le,scaleDeriv,hp.ne',divE]
      rw [HV.deriv,le_div_iff₀ hd,one_mul]
      exact hm.2 x hx
  have hD0nonneg : 0 ≤ scaleDeriv W c := by
    by_cases h : c = 0
    · rw [scaleDeriv,if_pos h]
      exact h0
    · simpa only [scaleDeriv,if_neg h] using
        EReal.coe_nonneg.mpr (hD c (lt_of_le_of_ne hc (Ne.symm (show c ≠ 0 from h)))).le
  have h0w : 0 ≤ w 0 := by
    change 0 ≤ barrierValue W c 0
    rw [barrierValue,if_neg (by simp),if_pos hc]
    unfold divE
    split
    · exact le_rfl
    · exact div_nonneg hW0 (EReal.toReal_nonneg hD0nonneg)
  have hC0w : ContinuousOn w (Ici 0) := by
    intro x hx
    by_cases hp : 0 < x
    · exact ((hD₁ x hp).continuousAt).continuousWithinAt
    · have hx0 : x = 0 := le_antisymm (le_of_not_gt hp) hx
      subst x
      by_cases h : c = 0
      · have H : ContinuousWithinAt (fun t : ℝ => t-c+a) (Ici 0) 0 :=
          ((continuous_id.sub continuous_const).add continuous_const).continuousWithinAt
        exact (continuousWithinAt_congr (fun t ht => hwTop t (by rw [h]; exact mem_Ici.mp ht))
          (hwTop 0 (by rw [h]))).2 H
      · have hp' : 0 < c := lt_of_le_of_ne hc (Ne.symm (show c ≠ 0 from h))
        have H : ContinuousWithinAt (fun t => divE (W t) (scaleDeriv W c)) (Ici 0) 0 := by
          unfold divE
          by_cases ht : scaleDeriv W c = ⊤
          · simp only [if_pos ht]; exact continuousWithinAt_const
          · simp only [if_neg ht]; exact (hW 0 (mem_Ici.mpr le_rfl)).div_const _
        apply H.congr_of_eventuallyEq
        · filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hp'),self_mem_nhdsWithin] with t ht ht0
          change barrierValue W c t = _
          simp [barrierValue,not_lt_of_ge (show 0 ≤ t from ht0),(show t < c from ht).le]
        · change barrierValue W c 0 = _
          simp [barrierValue,hc]
  have hM : MonotoneOn w (Ici 0) := (strictMonoOn_of_deriv_pos (convex_Ici 0) hC0w (fun x hx => by
    rw [interior_Ici] at hx
    exact zero_lt_one.trans_le (hSlope x hx))).monotoneOn
  have hwM : Monotone w := by
    intro x y hxy
    by_cases hx : 0 ≤ x
    · exact hM hx (hx.trans hxy) hxy
    · rw [hwNeg x (lt_of_not_ge hx)]
      by_cases hy : 0 ≤ y
      · exact h0w.trans (hM (mem_Ici.mpr le_rfl) (mem_Ici.mpr hy) hy)
      · rw [hwNeg y (lt_of_not_ge hy)]
  exact ⟨h0w,hC0w,hwM,hwNeg,hSlope⟩
