-- Prove2me | solution 1 for FeinbergLiang.ACOE.inventory_basic
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T12:17:02.285889+00:00
-- url     : https://prove2.me/submissions/4681c30a-62d5-44e2-966c-d392e19d0cab

import Mathlib
import Definitions.hex_19.hex_c7.Def_FeinbergLiang_ACOE_MDP
import Definitions.hex_4c.hex_59.Def_FeinbergLiang_ACOE_Inventory
open MeasureTheory ProbabilityTheory Filter Topology TopologicalSpace
open scoped ENNReal NNReal
open FeinbergLiang.ACOE

namespace FLA_BAS0

variable (D : InventoryData)

theorem h_cont : Continuous D.h :=
  continuousOn_univ.mp (D.h_convex.continuousOn isOpen_univ)

theorem h_scale (x t : ℝ) (ht : 1 ≤ t) : t * D.h x ≤ D.h (t * x) := by
  have ht0 : 0 < t := by linarith
  have := D.h_convex.2 (Set.mem_univ (t * x)) (Set.mem_univ 0) (show (0:ℝ) ≤ 1 / t by positivity)
    (show (0:ℝ) ≤ 1 - 1 / t by rw [sub_nonneg, div_le_one ht0]; exact ht)
    (show 1 / t + (1 - 1 / t) = (1:ℝ) by ring)
  have e : (1 / t) • (t * x) + (1 - 1 / t) • (0 : ℝ) = x := by
    simp [smul_eq_mul]; field_simp
  rw [e, D.h_zero] at this
  simp only [smul_eq_mul, mul_zero, add_zero] at this
  have := mul_le_mul_of_nonneg_left this ht0.le
  rw [← mul_assoc, mul_one_div_cancel ht0.ne', one_mul] at this
  exact this

theorem h_lower : ∃ R : ℝ, 0 < R ∧ ∀ x, |x| / R - 1 ≤ D.h x := by
  have htop : Tendsto D.h atTop atTop :=
    D.h_tendsto.mono_left (by rw [cocompact_eq_atBot_atTop]; exact le_sup_right)
  have hbot : Tendsto D.h atBot atTop :=
    D.h_tendsto.mono_left (by rw [cocompact_eq_atBot_atTop]; exact le_sup_left)
  obtain ⟨R0, hR0⟩ := eventually_atTop.1 (htop.eventually (eventually_ge_atTop 1))
  obtain ⟨R1, hR1⟩ := eventually_atBot.1 (hbot.eventually (eventually_ge_atTop 1))
  set R := max (max R0 (-R1)) 1 with hR
  have hRpos : 0 < R := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hhR : 1 ≤ D.h R := hR0 R (le_trans (le_max_left _ _) (le_max_left _ _))
  have hhR' : 1 ≤ D.h (-R) := hR1 (-R) (by
    have : -R1 ≤ R := le_trans (le_max_right _ _) (le_max_left _ _)
    linarith)
  refine ⟨R, hRpos, fun x => ?_⟩
  rcases le_or_gt R x with hx | hx
  · have ht : 1 ≤ x / R := by rw [le_div_iff₀ hRpos]; linarith
    have := h_scale D R (x / R) ht
    rw [div_mul_cancel₀ x hRpos.ne'] at this
    rw [abs_of_nonneg (by linarith)]
    nlinarith
  rcases le_or_gt x (-R) with hx' | hx'
  · have ht : 1 ≤ -x / R := by rw [le_div_iff₀ hRpos]; linarith
    have := h_scale D (-R) (-x / R) ht
    have e : -x / R * -R = x := by field_simp
    rw [e] at this
    rw [abs_of_neg (by linarith)]
    nlinarith
  · have : |x| < R := abs_lt.2 ⟨by linarith, hx⟩
    have : |x| / R < 1 := by rw [div_lt_one hRpos]; exact this
    linarith [D.h_nonneg x]

theorem integrable_id : Integrable (fun d : ℝ => d) D.μ := by
  obtain ⟨R, hR, hlow⟩ := h_lower D
  refine Integrable.mono' (g := fun d => R * (D.h (0 - d) + 1))
    (((D.h_integrable 0).add (integrable_const 1)).const_mul R)
    aestronglyMeasurable_id (Eventually.of_forall fun d => ?_)
  have := hlow (0 - d)
  rw [zero_sub, abs_neg] at this
  rw [Real.norm_eq_abs]
  have h2 : |d| / R ≤ D.h (0 - d) + 1 := by rw [zero_sub]; linarith
  rw [div_le_iff₀ hR] at h2
  linarith

theorem ae_nonneg : ∀ᵐ d ∂D.μ, 0 ≤ d := by
  rw [ae_iff]
  have : {a : ℝ | ¬0 ≤ a} = Set.Iio 0 := by ext; simp
  rw [this]; exact D.demand_nonneg

theorem L_convex : ConvexOn ℝ Set.univ (fun y => ∫ d, D.h (y - d) ∂D.μ) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  simp only [smul_eq_mul]
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add ((D.h_integrable x).const_mul a) ((D.h_integrable y).const_mul b)]
  refine integral_mono (D.h_integrable _)
    (((D.h_integrable x).const_mul a).add ((D.h_integrable y).const_mul b)) (fun d => ?_)
  have e : a * x + b * y - d = a • (x - d) + b • (y - d) := by
    simp only [smul_eq_mul]; linear_combination d * hab
  rw [e]
  have := D.h_convex.2 (Set.mem_univ (x - d)) (Set.mem_univ (y - d)) ha hb hab
  simpa [smul_eq_mul] using this

end FLA_BAS0

open FLA_BAS0 in
theorem solution (D : InventoryData) :
    Measurable (Function.uncurry (inventoryMDP D).cost) ∧
    (∀ (x : ℝ) (a : ℝ≥0) (f : ℝ → ℝ≥0∞), Measurable f →
      ∫⁻ y, f y ∂((inventoryMDP D).q (x, a)) = ∫⁻ d, f (x + a - d) ∂D.μ) ∧
    Continuous (fun y => ∫ d, D.h (y - d) ∂D.μ) ∧
    ConvexOn ℝ Set.univ (fun y => ∫ d, D.h (y - d) ∂D.μ) ∧
    (∀ y, 0 ≤ ∫ d, D.h (y - d) ∂D.μ) ∧
    Tendsto (fun y => ∫ d, D.h (y - d) ∂D.μ) (cocompact ℝ) atTop ∧
    Integrable (fun d : ℝ => d) D.μ ∧
    (∀ β : ℝ, alphaStar D < (β : EReal) →
      Tendsto (fun s => (1 - β) * D.cbar * s + ∫ d, D.h (s - d) ∂D.μ) atBot atTop) := by
  have hLc : Continuous (fun y => ∫ d, D.h (y - d) ∂D.μ) :=
    continuousOn_univ.mp ((L_convex D).continuousOn isOpen_univ)
  have hid := integrable_id D
  set m := ∫ d, d ∂D.μ with hm
  have hm0 : 0 ≤ m := integral_nonneg_of_ae (ae_nonneg D)
  refine ⟨?_, ?_, hLc, L_convex D, fun y => integral_nonneg (fun d => D.h_nonneg _), ?_, hid, ?_⟩
  · -- measurability of cost
    change Measurable (fun p : ℝ × ℝ≥0 => ENNReal.ofReal
      (D.K * (if 0 < p.2 then 1 else 0) + D.cbar * (p.2 : ℝ) + ∫ d, D.h (p.1 + p.2 - d) ∂D.μ))
    refine Measurable.ennreal_ofReal ?_
    refine Measurable.add (Measurable.add ?_ ?_) ?_
    · exact (Measurable.ite (measurableSet_lt measurable_const measurable_snd) measurable_const
        measurable_const).const_mul _
    · exact (measurable_coe_nnreal_real.comp measurable_snd).const_mul _
    · exact hLc.measurable.comp (measurable_fst.add (measurable_coe_nnreal_real.comp measurable_snd))
  · intro x a f hf
    have hg : Measurable (fun z : (ℝ × ℝ≥0) × ℝ => z.1.1 + (z.1.2 : ℝ) - z.2) := by fun_prop
    change ∫⁻ y, f y ∂(invKernel D (x, a)) = _
    unfold invKernel
    rw [Kernel.map_apply _ hg, Kernel.prod_apply, Kernel.deterministic_apply, Kernel.const_apply,
      Measure.dirac_prod, lintegral_map hf hg]
    exact (lintegral_map (f := fun z : (ℝ × ℝ≥0) × ℝ => f (z.1.1 + ↑z.1.2 - z.2))
      (hf.comp hg) measurable_prodMk_left)
  · -- coercive
    obtain ⟨R, hR, hlow⟩ := h_lower D
    have hb : ∀ y, |y - m| / R - 1 ≤ ∫ d, D.h (y - d) ∂D.μ := by
      intro y
      have hA : Integrable (fun d => |y - d| / R) D.μ :=
        (((integrable_const y).sub hid).abs.div_const R)
      have hi : Integrable (fun d => |y - d| / R - 1) D.μ := hA.sub (integrable_const 1)
      have h1 : ∫ d, (|y - d| / R - 1) ∂D.μ ≤ ∫ d, D.h (y - d) ∂D.μ :=
        integral_mono hi (D.h_integrable y) (fun d => hlow (y - d))
      have h2 : ∫ d, (|y - d| / R - 1) ∂D.μ = (∫ d, |y - d| ∂D.μ) / R - 1 := by
        rw [integral_sub hA (integrable_const 1), integral_div]; simp
      have h3 : |y - m| ≤ ∫ d, |y - d| ∂D.μ := by
        have : ∫ d, (y - d) ∂D.μ = y - m := by
          rw [integral_sub (integrable_const y) hid]; simp [hm]
        rw [← this]; exact abs_integral_le_integral_abs
      have : |y - m| / R ≤ (∫ d, |y - d| ∂D.μ) / R := div_le_div_of_nonneg_right h3 hR.le
      linarith
    rw [cocompact_eq_atBot_atTop]
    refine Tendsto.sup ?_ ?_
    · refine tendsto_atBot_atTop.2 fun c => ⟨m - R * (|c| + 1), fun y hy => ?_⟩
      have := hb y
      have hp : 0 ≤ R * (|c| + 1) := by positivity
      have h1 : R * (|c| + 1) ≤ |y - m| := by
        rw [abs_of_nonpos (show y - m ≤ 0 by linarith)]; linarith
      have h2 : |c| + 1 ≤ |y - m| / R := by rw [le_div_iff₀ hR]; linarith
      linarith [le_abs_self c]
    · refine tendsto_atTop_atTop.2 fun c => ⟨m + R * (|c| + 1), fun y hy => ?_⟩
      have := hb y
      have hp : 0 ≤ R * (|c| + 1) := by positivity
      have h1 : R * (|c| + 1) ≤ |y - m| := by
        rw [abs_of_nonneg (show 0 ≤ y - m by linarith)]; linarith
      have h2 : |c| + 1 ≤ |y - m| / R := by rw [le_div_iff₀ hR]; linarith
      linarith [le_abs_self c]
  · -- alphaStar growth
    intro β hβ
    set l := liminf (fun x : ℝ => ((D.h x / (D.cbar * x) : ℝ) : EReal)) atBot with hl
    have hβ' : (1 : EReal) + l < (β : EReal) := hβ
    have hl1 : l < ((β - 1 : ℝ) : EReal) := by
      by_contra h
      push Not at h
      have := add_le_add_left h (1 : EReal)
      rw [← EReal.coe_one, ← EReal.coe_add] at this
      rw [show β - 1 + 1 = β by ring, add_comm] at this
      exact absurd hβ' (not_lt.2 (by simpa using this))
    obtain ⟨q, hlq, hqβ⟩ := EReal.lt_iff_exists_real_btwn.1 hl1
    have hqβ' : q < β - 1 := EReal.coe_lt_coe_iff.1 hqβ
    have hfreq : ∃ᶠ x in atBot, ((D.h x / (D.cbar * x) : ℝ) : EReal) < q :=
      frequently_lt_of_liminf_lt (by isBoundedDefault) hlq
    obtain ⟨x1, hx1q, hx1⟩ := (hfreq.and_eventually (eventually_lt_atBot 0)).exists
    have hc := D.cbar_pos
    have hcx : D.cbar * x1 < 0 := mul_neg_of_pos_of_neg hc hx1
    have h1 : D.h x1 / (D.cbar * x1) < q := EReal.coe_lt_coe_iff.1 hx1q
    rw [div_lt_iff_of_neg hcx] at h1
    set κ := -q * D.cbar with hκ
    have hκβ : (1 - β) * D.cbar < κ := by rw [hκ]; nlinarith
    set κ0 := max κ 0 with hκ0
    have hκ0β : (1 - β) * D.cbar < κ0 := lt_of_lt_of_le hκβ (le_max_left _ _)
    have hlowx : ∀ x, x ≤ x1 → κ0 * (-x) ≤ D.h x := by
      intro x hx
      have ht : 1 ≤ x / x1 := by rw [le_div_iff_of_neg hx1]; linarith
      have := h_scale D x1 (x / x1) ht
      rw [div_mul_cancel₀ x hx1.ne] at this
      have hA : κ * (-x) ≤ D.h x := by
        have hx1ne : x1 ≠ 0 := hx1.ne
        have : x / x1 * (q * (D.cbar * x1)) = κ * (-x) := by
          rw [hκ]; field_simp
        have h2 : x / x1 * (q * (D.cbar * x1)) ≤ x / x1 * D.h x1 :=
          mul_le_mul_of_nonneg_left h1.le (by linarith)
        linarith
      rw [hκ0, max_mul_of_nonneg _ _ (by linarith : (0:ℝ) ≤ -x)]
      exact max_le hA (by rw [zero_mul]; exact D.h_nonneg x)
    have hLs : ∀ s, s ≤ x1 → κ0 * (-s) ≤ ∫ d, D.h (s - d) ∂D.μ := by
      intro s hs
      have hi : Integrable (fun d => κ0 * (d - s)) D.μ := (hid.sub (integrable_const s)).const_mul κ0
      have h2 : ∫ d, κ0 * (d - s) ∂D.μ ≤ ∫ d, D.h (s - d) ∂D.μ := by
        refine integral_mono_ae hi (D.h_integrable s) ?_
        filter_upwards [ae_nonneg D] with d hd
        have := hlowx (s - d) (by linarith)
        linarith
      have h3 : ∫ d, κ0 * (d - s) ∂D.μ = κ0 * (m - s) := by
        rw [integral_const_mul, integral_sub hid (integrable_const s)]; simp [hm]
      have : κ0 * (-s) ≤ κ0 * (m - s) := mul_le_mul_of_nonneg_left (by linarith)
        (le_max_right _ _)
      linarith
    set δ := κ0 - (1 - β) * D.cbar with hδ
    have hδ0 : 0 < δ := by rw [hδ]; linarith
    refine tendsto_atBot_atTop.2 fun c => ⟨min x1 (-(|c|) / δ), fun s hs => ?_⟩
    have hs1 : s ≤ x1 := le_trans hs (min_le_left _ _)
    have hs2 : s ≤ -(|c|) / δ := le_trans hs (min_le_right _ _)
    have := hLs s hs1
    have h4 : |c| ≤ δ * (-s) := by
      rw [le_div_iff₀ hδ0] at hs2; linarith
    have e : (1 - β) * D.cbar * s + κ0 * (-s) = δ * (-s) := by rw [hδ]; ring
    linarith [le_abs_self c]
