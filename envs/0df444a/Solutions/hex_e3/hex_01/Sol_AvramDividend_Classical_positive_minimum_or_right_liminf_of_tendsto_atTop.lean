-- Prove2me | solution 1 for AvramDividend.Classical.positive_minimum_or_right_liminf_of_tendsto_atTop
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-10-25T12:53:22.498738+00:00
-- url     : https://prove2.me/submissions/f687b907-de13-4bb1-afff-8619fbed8be0

import Theorems.hex_b2.hex_b3.Thm_AvramDividend_Classical_cstar_lt_top_of_deriv_continuous_tendsto_atTop
import Mathlib.Data.EReal.Basic
import Mathlib.Order.LiminfLimsup
import Mathlib.Topology.Order.LeftRightNhds

set_option pp.explicit true
set_option pp.fullNames true
set_option pp.universes true

open Filter Set Topology
open scoped ENNReal

/-- A coercive positive-axis continuous function has an interior minimum or its right liminf is minimal. -/
theorem solution
    (f : ℝ → ℝ)
    (hcont : ContinuousOn f (Ioi 0))
    (htop : Tendsto f atTop atTop) :
    (∃ a : ℝ, 0 < a ∧ ∀ x : ℝ, 0 < x → f a ≤ f x) ∨
      ∀ x : ℝ, 0 < x →
        Filter.liminf (fun y => (f y : EReal)) (𝓝[>] (0 : ℝ)) ≤
          (f x : EReal) := by
  classical
  by_cases hzero : ∀ x : ℝ, 0 < x →
      Filter.liminf (fun y => (f y : EReal)) (𝓝[>] (0 : ℝ)) ≤ (f x : EReal)
  · exact Or.inr hzero
  · push_neg at hzero
    obtain ⟨x₀, hx₀, hgap⟩ := hzero
    have hnear : ∀ᶠ y in 𝓝[>] (0 : ℝ), (f x₀ : EReal) < (f y : EReal) :=
      eventually_lt_of_lt_liminf hgap
    obtain ⟨d, hd, hsmall⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hnear
    obtain ⟨R, hlarge⟩ := eventually_atTop.mp
      (htop.eventually (eventually_ge_atTop (f x₀)))
    let l : ℝ := min (d / 2) x₀
    let u : ℝ := max R x₀
    have hdpos : 0 < d := by simpa only [mem_Ioi] using hd
    have hdhalfpos : 0 < d / 2 := div_pos hdpos (by norm_num)
    have hdhalflt : d / 2 < d := by linarith only [hdpos]
    have hl : 0 < l := lt_min hdhalfpos hx₀
    have hld : l < d := lt_of_le_of_lt (min_le_left _ _) hdhalflt
    have hxI : x₀ ∈ Icc l u := ⟨min_le_right _ _, le_max_right _ _⟩
    obtain ⟨a, ha, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨x₀, hxI⟩
      (hcont.mono (show Icc l u ⊆ Ioi 0 from
        fun x hx => lt_of_lt_of_le hl hx.1))
    have hax₀ : f a ≤ f x₀ := hmin hxI
    refine Or.inl ⟨a, lt_of_lt_of_le hl ha.1, ?_⟩
    intro x hx
    by_cases hxl : x < l
    · exact hax₀.trans (EReal.coe_lt_coe_iff.mp
        (hsmall ⟨hx, hxl.trans hld⟩)).le
    · by_cases hux : u < x
      · exact hax₀.trans (hlarge x ((le_max_left R x₀).trans hux.le))
      · exact hmin ⟨le_of_not_gt hxl, le_of_not_gt hux⟩
