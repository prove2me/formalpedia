-- Prove2me | solution 1 for HKOT23.GKKT.quarter_separated_card
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-02T10:19:33.571104+00:00
-- url     : https://prove2.me/submissions/6ae47109-c239-4013-90d0-a48af63e3d47

import Mathlib
set_option autoImplicit false
open MeasureTheory Metric Module
open scoped Function ENNReal
namespace HKOT23.GKKT
end HKOT23.GKKT
open HKOT23.GKKT

theorem solution {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (s : Finset E) (hs : ∀ c ∈ s, ‖c‖ ≤ 1)
    (h : ∀ c ∈ s, ∀ d ∈ s, c ≠ d → 1/4 ≤ ‖c-d‖) :
    s.card ≤ 9^finrank ℝ E := by
  classical
  borelize E
  let μ : Measure E := Measure.addHaar
  let δ : ℝ := 1/8
  let ρ : ℝ := 9/8
  have ρpos : 0 < ρ := by norm_num
  set A := ⋃ c ∈ s, ball (c:E) δ with hA
  have D : Set.Pairwise (s : Set E) (Disjoint on fun c => ball (c:E) δ) := by
    rintro c hc d hd hcd
    apply ball_disjoint_ball
    rw [dist_eq_norm]
    convert h c hc d hd hcd using 1 <;> norm_num [δ]
  have hsub : A ⊆ ball (0:E) ρ := by
    refine Set.iUnion₂_subset fun x hx => ?_
    apply ball_subset_ball'
    calc
      δ+dist x 0 ≤ δ+1 := by rw [dist_zero_right]; exact add_le_add le_rfl (hs x hx)
      _ = ρ := by norm_num [δ,ρ]
  have I : (s.card:ℝ≥0∞)*ENNReal.ofReal (δ^finrank ℝ E)*μ (ball 0 1) ≤
      ENNReal.ofReal (ρ^finrank ℝ E)*μ (ball 0 1) := by
    calc
      _ = μ A := by
        rw [hA,measure_biUnion_finset D (fun c _ => measurableSet_ball)]
        have hδ : 0 < δ := by norm_num [δ]
        simp only [μ.addHaar_ball_of_pos _ hδ,Finset.sum_const,nsmul_eq_mul,mul_assoc]
      _ ≤ μ (ball (0:E) ρ) := measure_mono hsub
      _ = _ := by rw [μ.addHaar_ball_of_pos _ ρpos]
  have J : (s.card:ℝ≥0∞)*ENNReal.ofReal (δ^finrank ℝ E) ≤
      ENNReal.ofReal (ρ^finrank ℝ E) :=
    (ENNReal.mul_le_mul_iff_left (measure_ball_pos μ 0 zero_lt_one).ne'
      measure_ball_lt_top.ne).mp I
  have K : (s.card:ℝ)*δ^finrank ℝ E ≤ ρ^finrank ℝ E := by
    simpa only [ENNReal.toReal_mul,ENNReal.toReal_natCast,
      ENNReal.toReal_ofReal (pow_nonneg (by norm_num [δ] : 0 ≤ δ) _)] using
      ENNReal.toReal_le_of_le_ofReal (pow_nonneg ρpos.le _) J
  have hδ : 0 < δ := by norm_num [δ]
  have H := (le_div_iff₀ (pow_pos hδ (finrank ℝ E))).mpr K
  rw [← div_pow] at H
  have hratio : ρ/δ=9 := by norm_num [ρ,δ]
  rw [hratio] at H
  exact_mod_cast H
