-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.actual_forward_capped_compensated_bound
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T15:50:06.683345+00:00
-- url     : https://prove2.me/submissions/c1f80aff-e39a-4164-af0c-0bf20d09e224

import Theorems.hex_0d.hex_e6.Thm_Kyprianou_Ch10_LampertiRepair_occupation_clock_remains_in_budget_at_or_before_inverse
import Theorems.hex_e4.hex_7c.Thm_Kyprianou_Ch10_Bridges_first_strict_negative_contacts_zero
import Theorems.hex_c3.hex_36.Thm_Kyprianou_Ch10_LampertiRepair_forward_inverse_cannot_pass_strict_negative
import Theorems.hex_73.hex_85.Thm_Kyprianou_Ch10_LampertiRepair_reciprocal_budget_bounds_killed_compensator
import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch10

theorem solution {Ω : Type} [MeasurableSpace Ω] (X : Levy.PositiveJumpPaths Ω)
    (hX : Levy.HasLevyLaw X) (w : Ω) (h0 : 0 ≤ X.path 0 w)
    (hm : Measurable (fun r : Time => X.path r w))
    (kill : Mass) (u t q : Time) (hq : 0 < (q : ℝ)) (ψ : ℝ)
    (ht : (t : Mass) ≤ Clock.inverse (Clock.reciprocal X.path w) (u : Mass)) :
    let L (r : Time) :=
      if (r : Mass) < kill then Real.exp (-((q : ℝ)*X.path r w)) else 0
    |L t - ψ * (∫ r in Ioc (0 : ℝ) (t : ℝ), L (Real.toNNReal r))| ≤
      1 + |ψ| *((q : ℝ)⁻¹*(u : ℝ)) := by
  let L (r : Time) := if (r : Mass) < kill then Real.exp (-((q : ℝ)*X.path r w)) else 0
  let θ := Clock.inverse (Clock.reciprocal X.path w) (u : Mass)
  let τ := Levy.firstStrictNegative X.path w
  have htτ : (t : Mass) ≤ τ := ht.trans (Kyprianou.Ch10.LampertiRepair.forward_inverse_cannot_pass_strict_negative (fun r => X.path r w) (fun r => hX.1 w r) u)
  have hxt : 0 ≤ X.path t w := by
    rcases eq_or_lt_of_le htτ with h|h
    · by_cases ht0 : t = 0
      · simpa [ht0] using h0
      · have htP : 0 < t := pos_iff_ne_zero.mpr ht0
        have hn : τ ≠ ⊤ := h ▸ ENNReal.coe_ne_top
        have hP : 0 < τ := h ▸ ENNReal.coe_pos.mpr htP
        have hAt : X.path τ.toNNReal w = 0 :=
          Kyprianou.Ch10.Bridges.first_strict_negative_contacts_zero X w (fun r => hX.1 w r) hn hP
        rw [← h, ENNReal.toNNReal_coe] at hAt
        exact hAt.ge
    · by_contra! hNeg
      have hh : τ ≤ (t : Mass) :=
        sInf_le ⟨ENNReal.coe_ne_top,by simpa only [ENNReal.toNNReal_coe] using hNeg⟩
      exact h.not_ge hh
  have hL : |L t| ≤ 1 := by
    by_cases h : (t : Mass) < kill
    · simp only [L,h,if_pos,abs_of_nonneg (Real.exp_nonneg _),Real.exp_le_one_iff]
      exact neg_nonpos.mpr (mul_nonneg hq.le hxt)
    · simp [L,h]
  have hBudget : Clock.reciprocal X.path w t ≤ (u : Mass) :=
    Kyprianou.Ch10.LampertiRepair.occupation_clock_remains_in_budget_at_or_before_inverse (fun r w => Clock.positiveReciprocal (X.path r w)) w (u : Mass) t ht
  have hExp (k : ℝ) (hk : 0 < k) (x : ℝ) :
      ENNReal.ofReal (Real.exp (-(k*x))) ≤
        ENNReal.ofReal k⁻¹ * Clock.positiveReciprocal x := by
    by_cases hx : 0 < x
    · simp only [Clock.positiveReciprocal, hx, if_pos]
      rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hk.le)]
      apply ENNReal.ofReal_le_ofReal
      rw [← mul_inv, ← one_div]
      apply (le_div_iff₀ (mul_pos hk hx)).2
      rw [mul_comm]
      exact (Real.mul_exp_neg_le_exp_neg_one (k*x)).trans
        (Real.exp_le_one_iff.mpr (by norm_num))
    · rw [Clock.positiveReciprocal, if_neg hx,
        ENNReal.mul_top (ENNReal.ofReal_pos.mpr (inv_pos.mpr hk)).ne']
      exact le_top
  have hp := (Kyprianou.Ch10.LampertiRepair.reciprocal_budget_bounds_killed_compensator
    hExp (fun r => X.path r w) hm (q : ℝ) hq kill u t hBudget).2
  change (∫ r in Ioc (0 : ℝ) (t : ℝ), L (Real.toNNReal r)) ∈
    Icc (0 : ℝ) ((q : ℝ)⁻¹*(u : ℝ)) at hp
  let C := ∫ r in Ioc (0 : ℝ) (t : ℝ), L (Real.toNNReal r)
  change |L t - ψ*C| ≤ _
  calc
    |L t - ψ*C| ≤ |L t| + |ψ * C| := abs_sub _ _
    _ ≤ _ := by
      rw [abs_mul,abs_of_nonneg hp.1]
      exact add_le_add hL (mul_le_mul_of_nonneg_left hp.2 (abs_nonneg _))
