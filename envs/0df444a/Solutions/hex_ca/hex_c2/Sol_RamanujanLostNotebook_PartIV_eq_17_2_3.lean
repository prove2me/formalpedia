-- Prove2me | solution 1 for RamanujanLostNotebook.PartIV.eq_17_2_3
-- status  : ACCEPTED   (prove)
-- author  : @ichxorya
-- created : 2026-12-10T06:32:59.865878+00:00
-- url     : https://prove2.me/submissions/d24c29a8-d14e-4e29-90e7-6e74b64eee4b

import Definitions.hex_5e.hex_44.Def_RamanujanLostNotebook_PartIV_ch17_arctanIntegral

set_option autoImplicit false

open RamanujanLostNotebook.PartIV

section Eq1723Helpers

private noncomputable def atanDiv (t : ℝ) : ℝ :=
  if t = 0 then 1 else Real.arctan t / t

private noncomputable def psiSin (y : ℝ) : ℝ :=
  if y = 0 then 1 else 2 * y / Real.sin (2 * y)

private lemma continuous_atanDiv : Continuous atanDiv := by
  rw [continuous_iff_continuousAt]
  intro t
  by_cases ht : t = 0
  · subst ht
    rw [continuousAt_iff_punctured_nhds]
    have hsl := (Real.hasDerivAt_arctan 0).tendsto_slope_zero
    have h1 : (1 / ((1 : ℝ) + 0 ^ 2) : ℝ) = atanDiv 0 := by
      dsimp [atanDiv]; norm_num
    rw [h1] at hsl
    refine hsl.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u hu
    have hu' : u ≠ 0 := hu
    simp [atanDiv, hu', Real.arctan_zero, smul_eq_mul, inv_mul_eq_div]
  · have hcont : ContinuousAt (fun u : ℝ => Real.arctan u / u) t :=
      Real.continuous_arctan.continuousAt.div continuousAt_id ht
    refine hcont.congr ?_
    filter_upwards [eventually_ne_nhds ht] with u hu
    simp [atanDiv, hu]

private lemma continuousAt_psiSin_zero : ContinuousAt psiSin 0 := by
  rw [continuousAt_iff_punctured_nhds]
  have hsl := (Real.hasDerivAt_sin 0).tendsto_slope_zero
  rw [Real.cos_zero] at hsl
  have hsl' : Filter.Tendsto (fun u : ℝ => Real.sin u / u) (nhdsWithin 0 {0}ᶜ) (nhds 1) := by
    refine hsl.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u hu
    simp [Real.sin_zero, smul_eq_mul, inv_mul_eq_div]
  have hmul2 : Filter.Tendsto (fun y : ℝ => 2 * y) (nhdsWithin 0 {0}ᶜ) (nhdsWithin 0 {0}ᶜ) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hc : Continuous (fun y : ℝ => 2 * y) := continuous_const.mul continuous_id
      have ht0 : Filter.Tendsto (fun y : ℝ => 2 * y) (nhds 0) (nhds (2 * (0 : ℝ))) :=
        hc.continuousAt
      rw [mul_zero] at ht0
      exact ht0.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with y hy
      have hy' : y ≠ 0 := hy
      exact mul_ne_zero two_ne_zero hy'
  have hcomp : Filter.Tendsto (fun y : ℝ => Real.sin (2 * y) / (2 * y))
      (nhdsWithin 0 {0}ᶜ) (nhds 1) := hsl'.comp hmul2
  have hinv := hcomp.inv₀ one_ne_zero
  rw [inv_one] at hinv
  have h0 : (1 : ℝ) = psiSin 0 := by dsimp [psiSin]; simp
  rw [h0] at hinv
  refine hinv.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  have hy' : y ≠ 0 := hy
  simp [psiSin, hy', inv_div]

private lemma continuousOn_psiSin {x : ℝ} (hx1 : x < Real.pi / 2) :
    ContinuousOn psiSin (Set.Icc 0 x) := by
  intro y hy
  by_cases hy0 : y = 0
  · subst hy0
    exact continuousAt_psiSin_zero.continuousWithinAt
  · have hy_pos : 0 < y := lt_of_le_of_ne hy.1 (Ne.symm hy0)
    have h2y_lt : 2 * y < Real.pi := by linarith [hy.2]
    have hsin_pos : 0 < Real.sin (2 * y) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) h2y_lt
    have hcont : ContinuousAt (fun u : ℝ => 2 * u / Real.sin (2 * u)) y :=
      (continuousAt_const.mul continuousAt_id).div
        (Real.continuous_sin.continuousAt.comp (continuousAt_const.mul continuousAt_id))
        hsin_pos.ne'
    exact (hcont.congr (by
      filter_upwards [eventually_ne_nhds hy0] with u hu
      simp [psiSin, hu])).continuousWithinAt

private lemma arctanIntegral_eq_atanDiv (u : ℝ) :
    arctanIntegral u = ∫ t in (0 : ℝ)..u, atanDiv t := by
  dsimp [arctanIntegral]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [MeasureTheory.Measure.ae_ne MeasureTheory.volume (0 : ℝ)] with t ht _
  simp [atanDiv, ht]

private lemma arctanIntegral_tan_eq {x : ℝ} (hx0 : 0 < x) (hx1 : x < Real.pi / 2) :
    arctanIntegral (Real.tan x) = ∫ y in (0 : ℝ)..x, psiSin y := by
  let F : ℝ → ℝ := fun z => ∫ t in (0 : ℝ)..Real.tan z, atanDiv t
  have hF_eq : ∀ z : ℝ, arctanIntegral (Real.tan z) = F z :=
    fun z => arctanIntegral_eq_atanDiv (Real.tan z)
  have hprim_cont : Continuous (fun u : ℝ => ∫ t in (0 : ℝ)..u, atanDiv t) :=
    intervalIntegral.continuous_primitive
      (fun a b => continuous_atanDiv.intervalIntegrable a b) 0
  have htan_cont : ContinuousOn Real.tan (Set.Icc 0 x) := by
    intro z hz
    have hz_lt : z < Real.pi / 2 := lt_of_le_of_lt hz.2 hx1
    have hcos_pos : 0 < Real.cos z :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hz.1], hz_lt⟩
    exact (Real.hasDerivAt_tan hcos_pos.ne').continuousAt.continuousWithinAt
  have hF_cont : ContinuousOn F (Set.Icc 0 x) := hprim_cont.comp_continuousOn htan_cont
  have hF_deriv : ∀ z ∈ Set.Ioo 0 x, HasDerivAt F (psiSin z) z := by
    intro z ⟨hz0, hzx⟩
    have hz_lt : z < Real.pi / 2 := lt_trans hzx hx1
    have hcos_pos : 0 < Real.cos z :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hz_lt⟩
    have hsin_pos : 0 < Real.sin z :=
      Real.sin_pos_of_pos_of_lt_pi hz0 (by linarith [Real.pi_pos])
    have htan_pos : 0 < Real.tan z := by
      rw [Real.tan_eq_sin_div_cos]
      exact div_pos hsin_pos hcos_pos
    have hd_outer : HasDerivAt (fun u : ℝ => ∫ t in (0 : ℝ)..u, atanDiv t)
        (atanDiv (Real.tan z)) (Real.tan z) :=
      (continuous_atanDiv.integral_hasStrictDerivAt 0 (Real.tan z)).hasDerivAt
    have hd_inner : HasDerivAt Real.tan (1 / Real.cos z ^ 2) z :=
      Real.hasDerivAt_tan hcos_pos.ne'
    have hd_comp : HasDerivAt F (atanDiv (Real.tan z) * (1 / Real.cos z ^ 2)) z :=
      hd_outer.comp z hd_inner
    refine hd_comp.congr_deriv ?_
    dsimp [atanDiv, psiSin]
    rw [if_neg htan_pos.ne', if_neg hz0.ne',
      Real.arctan_tan (by linarith [Real.pi_pos]) hz_lt,
      Real.tan_eq_sin_div_cos, Real.sin_two_mul]
    field_simp [hsin_pos.ne', hcos_pos.ne']
  have hint : IntervalIntegrable psiSin MeasureTheory.volume 0 x :=
    (continuousOn_psiSin hx1).intervalIntegrable_of_Icc hx0.le
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx0.le hF_cont hF_deriv hint
  have hF0 : F 0 = 0 := by dsimp [F]; simp
  rw [hF_eq x, hftc, hF0, sub_zero]

private lemma trig_sine_sum (y : ℝ) (N : ℕ) :
    2 * Real.sin (2 * y) * (∑ n ∈ Finset.range N, Real.sin ((4 * (n : ℝ) + 2) * y)) =
      1 - Real.cos (4 * (N : ℝ) * y) := by
  induction N with
  | zero =>
    simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    have hprod : 2 * Real.sin (2 * y) * Real.sin ((4 * (n : ℝ) + 2) * y) =
        Real.cos (4 * (n : ℝ) * y) - Real.cos (4 * ((n : ℝ) + 1) * y) := by
      have ha : 4 * (n : ℝ) * y = (4 * (n : ℝ) + 2) * y - 2 * y := by ring
      have hb : 4 * ((n : ℝ) + 1) * y = (4 * (n : ℝ) + 2) * y + 2 * y := by ring
      rw [ha, hb, Real.cos_sub, Real.cos_add]
      ring
    linarith

private lemma psiSin_decomp {x : ℝ} (hx1 : x < Real.pi / 2) (N : ℕ) :
    ∀ y ∈ Set.Icc 0 x,
      psiSin y =
        (∑ n ∈ Finset.range N, 4 * y * Real.sin ((4 * (n : ℝ) + 2) * y)) +
          psiSin y * Real.cos (4 * (N : ℝ) * y) := by
  intro y hy
  by_cases hy0 : y = 0
  · subst hy0
    simp [psiSin]
  · have hy_pos : 0 < y := lt_of_le_of_ne hy.1 (Ne.symm hy0)
    have hsin_pos : 0 < Real.sin (2 * y) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [hy.2])
    have htrig := trig_sine_sum y N
    have hsum_eq : (∑ n ∈ Finset.range N, 4 * y * Real.sin ((4 * (n : ℝ) + 2) * y)) =
        2 * y * (2 * Real.sin (2 * y) *
          ∑ n ∈ Finset.range N, Real.sin ((4 * (n : ℝ) + 2) * y)) / Real.sin (2 * y) := by
      rw [eq_div_iff hsin_pos.ne', Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun n _ => by ring)
    rw [hsum_eq, htrig]
    dsimp [psiSin]
    rw [if_neg hy0]
    ring

private lemma integral_four_y_sin (x : ℝ) (n : ℕ) :
    (∫ y in (0 : ℝ)..x, 4 * y * Real.sin ((4 * (n : ℝ) + 2) * y)) =
      Real.sin ((4 * (n : ℝ) + 2) * x) / (2 * (n : ℝ) + 1) ^ 2 -
        x * (2 * Real.cos ((4 * (n : ℝ) + 2) * x) / (2 * (n : ℝ) + 1)) := by
  set m : ℝ := 2 * (n : ℝ) + 1
  have hm_pos : 0 < m := by dsimp [m]; positivity
  have hw : 4 * (n : ℝ) + 2 = 2 * m := by dsimp [m]; ring
  rw [hw]
  let G : ℝ → ℝ := fun y =>
    Real.sin (2 * m * y) / m ^ 2 - 2 * y * Real.cos (2 * m * y) / m
  have hdG : ∀ y ∈ Set.uIcc 0 x, HasDerivAt G (4 * y * Real.sin (2 * m * y)) y := by
    intro y _
    have hd_lin : HasDerivAt (fun u : ℝ => 2 * m * u) (2 * m * 1) y :=
      (hasDerivAt_id y).const_mul (2 * m)
    have hd_s : HasDerivAt (fun u : ℝ => Real.sin (2 * m * u))
        (Real.cos (2 * m * y) * (2 * m * 1)) y :=
      (Real.hasDerivAt_sin (2 * m * y)).comp y hd_lin
    have hd_c : HasDerivAt (fun u : ℝ => Real.cos (2 * m * u))
        (-Real.sin (2 * m * y) * (2 * m * 1)) y :=
      (Real.hasDerivAt_cos (2 * m * y)).comp y hd_lin
    have hd1 := hd_s.div_const (m ^ 2)
    have hd2 := (((hasDerivAt_id' y).const_mul 2).mul hd_c).div_const m
    refine (hd1.sub hd2).congr_deriv ?_
    field_simp [hm_pos.ne']
    ring
  have hint : IntervalIntegrable (fun y : ℝ => 4 * y * Real.sin (2 * m * y))
      MeasureTheory.volume 0 x :=
    ((continuous_const.mul continuous_id).mul
      (Real.continuous_sin.comp (continuous_const.mul continuous_id))).intervalIntegrable 0 x
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hdG hint]
  dsimp [G]
  simp
  ring

private lemma integral_finset_four_y_sin (x : ℝ) (N : ℕ) :
    (∫ y in (0 : ℝ)..x, ∑ n ∈ Finset.range N, 4 * y * Real.sin ((4 * (n : ℝ) + 2) * y)) =
      (∑ n ∈ Finset.range N, Real.sin ((4 * (n : ℝ) + 2) * x) / (2 * (n : ℝ) + 1) ^ 2) -
        x * (∑ n ∈ Finset.range N, 2 * Real.cos ((4 * (n : ℝ) + 2) * x) / (2 * (n : ℝ) + 1)) := by
  induction N with
  | zero =>
    simp
  | succ n ih =>
    have hfun : (fun y : ℝ => ∑ k ∈ Finset.range (n + 1), 4 * y * Real.sin ((4 * (k : ℝ) + 2) * y)) =
        (fun y : ℝ => (∑ k ∈ Finset.range n, 4 * y * Real.sin ((4 * (k : ℝ) + 2) * y)) +
          4 * y * Real.sin ((4 * (n : ℝ) + 2) * y)) := by
      ext y
      exact Finset.sum_range_succ _ n
    have hint1 : IntervalIntegrable
        (fun y : ℝ => ∑ k ∈ Finset.range n, 4 * y * Real.sin ((4 * (k : ℝ) + 2) * y))
        MeasureTheory.volume 0 x :=
      (continuous_finsetSum _ (fun k _ =>
        (continuous_const.mul continuous_id).mul
          (Real.continuous_sin.comp (continuous_const.mul continuous_id)))).intervalIntegrable 0 x
    have hint2 : IntervalIntegrable
        (fun y : ℝ => 4 * y * Real.sin ((4 * (n : ℝ) + 2) * y))
        MeasureTheory.volume 0 x :=
      ((continuous_const.mul continuous_id).mul
        (Real.continuous_sin.comp (continuous_const.mul continuous_id))).intervalIntegrable 0 x
    rw [hfun, intervalIntegral.integral_add hint1 hint2, ih, integral_four_y_sin x n,
      Finset.sum_range_succ, Finset.sum_range_succ]
    ring

private lemma partial_identity {x : ℝ} (hx0 : 0 < x) (hx1 : x < Real.pi / 2) (N : ℕ) :
    arctanIntegral (Real.tan x) =
      (∑ n ∈ Finset.range N, Real.sin ((4 * (n : ℝ) + 2) * x) / (2 * (n : ℝ) + 1) ^ 2) -
        x * (∑ n ∈ Finset.range N, 2 * Real.cos ((4 * (n : ℝ) + 2) * x) / (2 * (n : ℝ) + 1)) +
        ∫ y in (0 : ℝ)..x, psiSin y * Real.cos (4 * (N : ℝ) * y) := by
  rw [arctanIntegral_tan_eq hx0 hx1]
  have hcongr : (∫ y in (0 : ℝ)..x, psiSin y) =
      ∫ y in (0 : ℝ)..x,
        ((∑ n ∈ Finset.range N, 4 * y * Real.sin ((4 * (n : ℝ) + 2) * y)) +
          psiSin y * Real.cos (4 * (N : ℝ) * y)) := by
    refine intervalIntegral.integral_congr ?_
    intro y hy
    rw [Set.uIcc_of_le hx0.le] at hy
    exact psiSin_decomp hx1 N y hy
  have hint1 : IntervalIntegrable
      (fun y : ℝ => ∑ n ∈ Finset.range N, 4 * y * Real.sin ((4 * (n : ℝ) + 2) * y))
      MeasureTheory.volume 0 x :=
    (continuous_finsetSum _ (fun k _ =>
      (continuous_const.mul continuous_id).mul
        (Real.continuous_sin.comp (continuous_const.mul continuous_id)))).intervalIntegrable 0 x
  have hint2 : IntervalIntegrable
      (fun y : ℝ => psiSin y * Real.cos (4 * (N : ℝ) * y))
      MeasureTheory.volume 0 x :=
    ((continuousOn_psiSin hx1).mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id)).continuousOn).intervalIntegrable_of_Icc hx0.le
  rw [hcongr, intervalIntegral.integral_add hint1 hint2, integral_finset_four_y_sin x N]

private lemma riemann_lebesgue_psiSin {x : ℝ} (hx0 : 0 < x) (hx1 : x < Real.pi / 2) :
    Filter.Tendsto
      (fun N : ℕ => ∫ y in (0 : ℝ)..x, psiSin y * Real.cos (4 * (N : ℝ) * y))
      Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn (continuousOn_psiSin hx1)
  set M : ℝ := max M₀ 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right M₀ 1)
  have hM_bound : ∀ y ∈ Set.Icc 0 x, ‖psiSin y‖ ≤ M :=
    fun y hy => le_trans (hM₀ y hy) (le_max_left M₀ 1)
  set δ : ℝ := min (x / 2) (ε / (4 * M))
  have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
  have hδ_lt_x : δ < x := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hδ_le_eps : M * δ ≤ ε / 4 := by
    have h1 : δ ≤ ε / (4 * M) := min_le_right _ _
    have h2 : M * δ ≤ M * (ε / (4 * M)) := mul_le_mul_of_nonneg_left h1 hM_pos.le
    have h3 : M * (ε / (4 * M)) = ε / 4 := by field_simp [hM_pos.ne']
    linarith
  let psiDeriv : ℝ → ℝ := fun y =>
    (2 * Real.sin (2 * y) - 4 * y * Real.cos (2 * y)) / Real.sin (2 * y) ^ 2
  have hpsiDeriv_cont : ContinuousOn psiDeriv (Set.Icc δ x) := by
    intro y hy
    have hy_pos : 0 < y := lt_of_lt_of_le hδ_pos hy.1
    have hsin_pos : 0 < Real.sin (2 * y) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [hy.2])
    have hnum_c : ContinuousAt (fun u : ℝ => 2 * Real.sin (2 * u) - 4 * u * Real.cos (2 * u)) y :=
      (continuousAt_const.mul
        (Real.continuous_sin.continuousAt.comp (continuousAt_const.mul continuousAt_id))).sub
        ((continuousAt_const.mul continuousAt_id).mul
          (Real.continuous_cos.continuousAt.comp (continuousAt_const.mul continuousAt_id)))
    have hden_c : ContinuousAt (fun u : ℝ => Real.sin (2 * u) ^ 2) y :=
      (Real.continuous_sin.continuousAt.comp (continuousAt_const.mul continuousAt_id)).pow 2
    exact (hnum_c.div hden_c (pow_ne_zero 2 hsin_pos.ne')).continuousWithinAt
  have hd_psi : ∀ y ∈ Set.Icc δ x, HasDerivAt psiSin (psiDeriv y) y := by
    intro y hy
    have hy_pos : 0 < y := lt_of_lt_of_le hδ_pos hy.1
    have hsin_pos : 0 < Real.sin (2 * y) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [hy.2])
    have hd_2u : HasDerivAt (fun u : ℝ => 2 * u) (2 * 1) y :=
      (hasDerivAt_id' y).const_mul (2 : ℝ)
    have hd_den : HasDerivAt (fun u : ℝ => Real.sin (2 * u)) (Real.cos (2 * y) * (2 * 1)) y :=
      (Real.hasDerivAt_sin (2 * y)).comp y hd_2u
    have hd_quot : HasDerivAt (fun u : ℝ => 2 * u / Real.sin (2 * u)) (psiDeriv y) y :=
      (hd_2u.div hd_den hsin_pos.ne').congr_deriv (by dsimp [psiDeriv]; ring)
    refine hd_quot.congr_of_eventuallyEq ?_
    filter_upwards [eventually_ne_nhds hy_pos.ne'] with u hu
    simp [psiSin, hu]
  obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hpsiDeriv_cont
  set M₁' : ℝ := max M₁ 0
  have hM₁'_nonneg : 0 ≤ M₁' := le_max_right M₁ 0
  set K : ℝ := 2 * M + M₁' * (x - δ)
  have hK_pos : 0 < K := by
    dsimp [K]
    have : 0 ≤ M₁' * (x - δ) := mul_nonneg hM₁'_nonneg (by linarith)
    linarith
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (K / (2 * ε))
  refine ⟨max N₀ 1, fun N hN => ?_⟩
  have hN1 : 1 ≤ N := le_trans (le_max_right N₀ 1) hN
  have hN0 : N₀ ≤ N := le_trans (le_max_left N₀ 1) hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have h4N_pos : (0 : ℝ) < 4 * (N : ℝ) := by positivity
  have hint_all : IntervalIntegrable
      (fun y : ℝ => psiSin y * Real.cos (4 * (N : ℝ) * y))
      MeasureTheory.volume 0 x :=
    ((continuousOn_psiSin hx1).mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id)).continuousOn).intervalIntegrable_of_Icc hx0.le
  have hint_left : IntervalIntegrable
      (fun y : ℝ => psiSin y * Real.cos (4 * (N : ℝ) * y))
      MeasureTheory.volume 0 δ :=
    hint_all.mono_set (Set.uIcc_subset_uIcc_left (by rw [Set.uIcc_of_le hx0.le]; exact ⟨hδ_pos.le, hδ_lt_x.le⟩))
  have hint_right : IntervalIntegrable
      (fun y : ℝ => psiSin y * Real.cos (4 * (N : ℝ) * y))
      MeasureTheory.volume δ x :=
    hint_all.mono_set (Set.uIcc_subset_uIcc_right (by rw [Set.uIcc_of_le hx0.le]; exact ⟨hδ_pos.le, hδ_lt_x.le⟩))
  rw [dist_zero_right, ← intervalIntegral.integral_add_adjacent_intervals hint_left hint_right]
  have hleft_le : ‖∫ y in (0 : ℝ)..δ, psiSin y * Real.cos (4 * (N : ℝ) * y)‖ ≤ ε / 4 := by
    have hb : ‖∫ y in (0 : ℝ)..δ, psiSin y * Real.cos (4 * (N : ℝ) * y)‖ ≤ M * |δ - 0| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const (fun y hy => ?_)
      rw [Set.uIoc_of_le hδ_pos.le] at hy
      rw [norm_mul]
      have hp : ‖psiSin y‖ ≤ M := hM_bound y ⟨hy.1.le, le_trans hy.2 hδ_lt_x.le⟩
      have hc : ‖Real.cos (4 * (N : ℝ) * y)‖ ≤ 1 := by
        rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _
      calc ‖psiSin y‖ * ‖Real.cos (4 * (N : ℝ) * y)‖
          ≤ M * 1 := mul_le_mul hp hc (norm_nonneg _) hM_pos.le
        _ = M := mul_one M
    rw [sub_zero, abs_of_pos hδ_pos] at hb
    exact le_trans hb hδ_le_eps
  let H : ℝ → ℝ := fun y => psiSin y * Real.sin (4 * (N : ℝ) * y) / (4 * (N : ℝ))
  have hdH : ∀ y ∈ Set.uIcc δ x,
      HasDerivAt H (psiDeriv y * Real.sin (4 * (N : ℝ) * y) / (4 * (N : ℝ)) +
        psiSin y * Real.cos (4 * (N : ℝ) * y)) y := by
    intro y hy
    rw [Set.uIcc_of_le hδ_lt_x.le] at hy
    have hd_4Ny : HasDerivAt (fun u : ℝ => 4 * (N : ℝ) * u) (4 * (N : ℝ) * 1) y :=
      (hasDerivAt_id y).const_mul (4 * (N : ℝ))
    have hd_sin : HasDerivAt (fun u : ℝ => Real.sin (4 * (N : ℝ) * u))
        (Real.cos (4 * (N : ℝ) * y) * (4 * (N : ℝ) * 1)) y :=
      (Real.hasDerivAt_sin (4 * (N : ℝ) * y)).comp y hd_4Ny
    refine (((hd_psi y hy).mul hd_sin).div_const (4 * (N : ℝ))).congr_deriv ?_
    field_simp [h4N_pos.ne']
  have hint_p1 : IntervalIntegrable
      (fun y : ℝ => psiDeriv y * Real.sin (4 * (N : ℝ) * y) / (4 * (N : ℝ)))
      MeasureTheory.volume δ x :=
    ((hpsiDeriv_cont.mul
      (Real.continuous_sin.comp (continuous_const.mul continuous_id)).continuousOn).div_const
      (4 * (N : ℝ))).intervalIntegrable_of_Icc hδ_lt_x.le
  have hftc_H := intervalIntegral.integral_eq_sub_of_hasDerivAt hdH (hint_p1.add hint_right)
  rw [intervalIntegral.integral_add hint_p1 hint_right] at hftc_H
  have hright_eq : (∫ y in δ..x, psiSin y * Real.cos (4 * (N : ℝ) * y)) =
      H x - H δ - ∫ y in δ..x, psiDeriv y * Real.sin (4 * (N : ℝ) * y) / (4 * (N : ℝ)) := by
    linarith
  have hHx : ‖H x‖ ≤ M / (4 * (N : ℝ)) := by
    change ‖psiSin x * Real.sin (4 * (N : ℝ) * x) / (4 * (N : ℝ))‖ ≤ M / (4 * (N : ℝ))
    rw [norm_div, norm_mul, Real.norm_of_nonneg h4N_pos.le]
    have hp : ‖psiSin x‖ ≤ M := hM_bound x ⟨hx0.le, le_rfl⟩
    have hs : ‖Real.sin (4 * (N : ℝ) * x)‖ ≤ 1 := by
      rw [Real.norm_eq_abs]; exact Real.abs_sin_le_one _
    exact div_le_div_of_nonneg_right
      (by calc ‖psiSin x‖ * ‖Real.sin (4 * (N : ℝ) * x)‖ ≤ M * 1 :=
            mul_le_mul hp hs (norm_nonneg _) hM_pos.le
          _ = M := mul_one M) h4N_pos.le
  have hHd : ‖H δ‖ ≤ M / (4 * (N : ℝ)) := by
    change ‖psiSin δ * Real.sin (4 * (N : ℝ) * δ) / (4 * (N : ℝ))‖ ≤ M / (4 * (N : ℝ))
    rw [norm_div, norm_mul, Real.norm_of_nonneg h4N_pos.le]
    have hp : ‖psiSin δ‖ ≤ M := hM_bound δ ⟨hδ_pos.le, hδ_lt_x.le⟩
    have hs : ‖Real.sin (4 * (N : ℝ) * δ)‖ ≤ 1 := by
      rw [Real.norm_eq_abs]; exact Real.abs_sin_le_one _
    exact div_le_div_of_nonneg_right
      (by calc ‖psiSin δ‖ * ‖Real.sin (4 * (N : ℝ) * δ)‖ ≤ M * 1 :=
            mul_le_mul hp hs (norm_nonneg _) hM_pos.le
          _ = M := mul_one M) h4N_pos.le
  have hrem_int : ‖∫ y in δ..x, psiDeriv y * Real.sin (4 * (N : ℝ) * y) / (4 * (N : ℝ))‖ ≤
      (M₁' / (4 * (N : ℝ))) * (x - δ) := by
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := δ) (b := x) (C := M₁' / (4 * (N : ℝ)))
      (f := fun y => psiDeriv y * Real.sin (4 * (N : ℝ) * y) / (4 * (N : ℝ)))
      (fun y hy => by
        rw [Set.uIoc_of_le hδ_lt_x.le] at hy
        rw [norm_div, norm_mul, Real.norm_of_nonneg h4N_pos.le]
        have hp : ‖psiDeriv y‖ ≤ M₁' :=
          le_trans (hM₁ y ⟨hy.1.le, hy.2⟩) (le_max_left M₁ 0)
        have hs : ‖Real.sin (4 * (N : ℝ) * y)‖ ≤ 1 := by
          rw [Real.norm_eq_abs]; exact Real.abs_sin_le_one _
        exact div_le_div_of_nonneg_right
          (by calc ‖psiDeriv y‖ * ‖Real.sin (4 * (N : ℝ) * y)‖ ≤ M₁' * 1 :=
                mul_le_mul hp hs (norm_nonneg _) hM₁'_nonneg
              _ = M₁' := mul_one M₁') h4N_pos.le)
    rwa [abs_of_pos (by linarith : 0 < x - δ)] at hb
  have hright_le : ‖∫ y in δ..x, psiSin y * Real.cos (4 * (N : ℝ) * y)‖ ≤ K / (4 * (N : ℝ)) := by
    rw [hright_eq]
    have htri1 := norm_sub_le (H x - H δ)
      (∫ y in δ..x, psiDeriv y * Real.sin (4 * (N : ℝ) * y) / (4 * (N : ℝ)))
    have htri2 := norm_sub_le (H x) (H δ)
    have halg : M / (4 * (N : ℝ)) + M / (4 * (N : ℝ)) + (M₁' / (4 * (N : ℝ))) * (x - δ) =
        K / (4 * (N : ℝ)) := by
      dsimp [K]; field_simp [h4N_pos.ne']; ring
    linarith
  have hK_lt : K / (4 * (N : ℝ)) < ε / 2 := by
    have hN0_real : (N₀ : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN0
    have hgt : K / (2 * ε) < (N : ℝ) := lt_of_lt_of_le hN₀ hN0_real
    rw [div_lt_iff₀ (by positivity)] at hgt
    rw [div_lt_div_iff₀ h4N_pos (by norm_num)]
    linarith
  have htot := norm_add_le
    (∫ y in (0 : ℝ)..δ, psiSin y * Real.cos (4 * (N : ℝ) * y))
    (∫ y in δ..x, psiSin y * Real.cos (4 * (N : ℝ) * y))
  linarith

private lemma real_cos_geom_sum (x r : ℝ) (N : ℕ) :
    (1 - 2 * r ^ 2 * Real.cos (4 * x) + r ^ 4) *
        (∑ n ∈ Finset.range N, 2 * r ^ (2 * n) * Real.cos ((4 * (n : ℝ) + 2) * x)) =
      2 * (1 - r ^ 2) * Real.cos (2 * x) -
        r ^ (2 * N) *
          (2 * Real.cos ((4 * (N : ℝ) + 2) * x) - 2 * r ^ 2 * Real.cos ((4 * (N : ℝ) - 2) * x)) := by
  induction N with
  | zero =>
    simp
    ring
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    have hc1 : Real.cos ((4 * ((n : ℝ) + 1) - 2) * x) = Real.cos ((4 * (n : ℝ) + 2) * x) := by
      congr 1; ring
    have hc2 : 2 * Real.cos (4 * x) * Real.cos ((4 * (n : ℝ) + 2) * x) =
        Real.cos ((4 * ((n : ℝ) + 1) + 2) * x) + Real.cos ((4 * (n : ℝ) - 2) * x) := by
      have ha : (4 * ((n : ℝ) + 1) + 2) * x = (4 * (n : ℝ) + 2) * x + 4 * x := by ring
      have hb : (4 * (n : ℝ) - 2) * x = (4 * (n : ℝ) + 2) * x - 4 * x := by ring
      rw [ha, hb, Real.cos_add, Real.cos_sub]
      ring
    rw [hc1, show 2 * (n + 1) = 2 * n + 2 by ring, pow_add r (2 * n) 2]
    linear_combination -(2 * r ^ (2 * n) * r ^ 2) * hc2

private lemma denom_factor_and_pos {x : ℝ} (hx0 : 0 < x) (hx1 : x < Real.pi / 2) (r : ℝ) :
    1 - 2 * r ^ 2 * Real.cos (4 * x) + r ^ 4 =
      (1 - 2 * r * Real.cos (2 * x) + r ^ 2) * (1 + 2 * r * Real.cos (2 * x) + r ^ 2) ∧
    Real.sin (2 * x) ^ 2 ≤ 1 - 2 * r * Real.cos (2 * x) + r ^ 2 ∧
    Real.sin (2 * x) ^ 2 ≤ 1 + 2 * r * Real.cos (2 * x) + r ^ 2 ∧
    Real.sin (2 * x) ^ 4 ≤ 1 - 2 * r ^ 2 * Real.cos (4 * x) + r ^ 4 := by
  have _ := hx0
  have _ := hx1
  have hpyth := Real.sin_sq_add_cos_sq (2 * x)
  have hcos4 : Real.cos (4 * x) = 2 * Real.cos (2 * x) ^ 2 - 1 := by
    rw [show 4 * x = 2 * (2 * x) by ring, Real.cos_two_mul]
  have hfac : 1 - 2 * r ^ 2 * Real.cos (4 * x) + r ^ 4 =
      (1 - 2 * r * Real.cos (2 * x) + r ^ 2) * (1 + 2 * r * Real.cos (2 * x) + r ^ 2) := by
    rw [hcos4]
    ring
  have hlo1 : Real.sin (2 * x) ^ 2 ≤ 1 - 2 * r * Real.cos (2 * x) + r ^ 2 := by
    have hsq : 0 ≤ (r - Real.cos (2 * x)) ^ 2 := sq_nonneg _
    nlinarith
  have hlo2 : Real.sin (2 * x) ^ 2 ≤ 1 + 2 * r * Real.cos (2 * x) + r ^ 2 := by
    have hsq : 0 ≤ (r + Real.cos (2 * x)) ^ 2 := sq_nonneg _
    nlinarith
  refine ⟨hfac, hlo1, hlo2, ?_⟩
  rw [hfac, show Real.sin (2 * x) ^ 4 = Real.sin (2 * x) ^ 2 * Real.sin (2 * x) ^ 2 by ring]
  exact mul_le_mul hlo1 hlo2 (sq_nonneg _) (le_trans (sq_nonneg _) hlo1)

private lemma integral_r_pow_even (n : ℕ) :
    (∫ r in (0 : ℝ)..1, r ^ (2 * n)) = 1 / (2 * (n : ℝ) + 1) := by
  have hd_pos : (0 : ℝ) < 2 * (n : ℝ) + 1 := by positivity
  have hd : ∀ r ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun u : ℝ => u ^ (2 * n + 1) / (2 * (n : ℝ) + 1)) (r ^ (2 * n)) r := by
    intro r _
    refine ((hasDerivAt_pow (2 * n + 1) r).div_const (2 * (n : ℝ) + 1)).congr_deriv ?_
    push_cast
    field_simp [hd_pos.ne']
  have hint : IntervalIntegrable (fun r : ℝ => r ^ (2 * n)) MeasureTheory.volume 0 1 :=
    (continuous_pow (2 * n)).intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
  simp

private lemma integral_rational_kernel {x : ℝ} (hx0 : 0 < x) (hx1 : x < Real.pi / 2) :
    (∫ r in (0 : ℝ)..1,
      2 * (1 - r ^ 2) * Real.cos (2 * x) / (1 - 2 * r ^ 2 * Real.cos (4 * x) + r ^ 4)) =
      -Real.log (Real.tan x) := by
  have hsin2_pos : 0 < Real.sin (2 * x) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith)
  have hsin_pos : 0 < Real.sin x :=
    Real.sin_pos_of_pos_of_lt_pi hx0 (by linarith [Real.pi_pos])
  have hcos_pos : 0 < Real.cos x :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hx1⟩
  let qm : ℝ → ℝ := fun r => 1 - 2 * r * Real.cos (2 * x) + r ^ 2
  let qp : ℝ → ℝ := fun r => 1 + 2 * r * Real.cos (2 * x) + r ^ 2
  let K : ℝ → ℝ := fun r => -(1 / 2 : ℝ) * (Real.log (qm r) - Real.log (qp r))
  have hdK : ∀ r ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt K
        (2 * (1 - r ^ 2) * Real.cos (2 * x) / (1 - 2 * r ^ 2 * Real.cos (4 * x) + r ^ 4)) r := by
    intro r _
    have ⟨hfac, hlo1, hlo2, _⟩ := denom_factor_and_pos hx0 hx1 r
    have hqm_pos : 0 < qm r := lt_of_lt_of_le (pow_pos hsin2_pos 2) hlo1
    have hqp_pos : 0 < qp r := lt_of_lt_of_le (pow_pos hsin2_pos 2) hlo2
    have hd_qm : HasDerivAt qm (-2 * Real.cos (2 * x) + 2 * r) r := by
      have h := ((hasDerivAt_const r (1 : ℝ)).sub
        (((hasDerivAt_id' r).const_mul (2 : ℝ)).mul_const (Real.cos (2 * x)))).add (hasDerivAt_pow 2 r)
      exact h.congr_deriv (by push_cast; ring)
    have hd_qp : HasDerivAt qp (2 * Real.cos (2 * x) + 2 * r) r := by
      have h := ((hasDerivAt_const r (1 : ℝ)).add
        (((hasDerivAt_id' r).const_mul (2 : ℝ)).mul_const (Real.cos (2 * x)))).add (hasDerivAt_pow 2 r)
      exact h.congr_deriv (by push_cast; ring)
    have hd_log := ((hd_qm.log hqm_pos.ne').sub (hd_qp.log hqp_pos.ne')).const_mul (-(1 / 2 : ℝ))
    refine hd_log.congr_deriv ?_
    rw [hfac]
    change -(1 / 2 : ℝ) * ((-2 * Real.cos (2 * x) + 2 * r) / qm r -
      (2 * Real.cos (2 * x) + 2 * r) / qp r) =
      2 * (1 - r ^ 2) * Real.cos (2 * x) / (qm r * qp r)
    field_simp [hqm_pos.ne', hqp_pos.ne']
    dsimp [qm, qp]
    ring
  have hint : IntervalIntegrable
      (fun r : ℝ => 2 * (1 - r ^ 2) * Real.cos (2 * x) / (1 - 2 * r ^ 2 * Real.cos (4 * x) + r ^ 4))
      MeasureTheory.volume 0 1 := by
    refine ContinuousOn.intervalIntegrable_of_Icc zero_le_one (fun r _ => ?_)
    have ⟨_, _, _, hden4⟩ := denom_factor_and_pos hx0 hx1 r
    have hden_pos : 0 < 1 - 2 * r ^ 2 * Real.cos (4 * x) + r ^ 4 :=
      lt_of_lt_of_le (pow_pos hsin2_pos 4) hden4
    exact (((continuousAt_const.mul (continuousAt_const.sub (continuousAt_id.pow 2))).mul
      continuousAt_const).div
      ((continuousAt_const.sub ((continuousAt_const.mul (continuousAt_id.pow 2)).mul
        continuousAt_const)).add (continuousAt_id.pow 4))
      hden_pos.ne').continuousWithinAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hdK hint]
  have hK0 : K 0 = 0 := by dsimp [K, qm, qp]; simp
  rw [hK0, sub_zero]
  dsimp [K, qm, qp]
  have hqm1 : 1 - 2 * 1 * Real.cos (2 * x) + 1 ^ 2 = 4 * Real.sin x ^ 2 := by
    rw [Real.cos_two_mul']
    have := Real.sin_sq_add_cos_sq x
    linarith
  have hqp1 : 1 + 2 * 1 * Real.cos (2 * x) + 1 ^ 2 = 4 * Real.cos x ^ 2 := by
    rw [Real.cos_two_mul]
    ring
  rw [hqm1, hqp1, ← Real.log_div (by positivity) (by positivity)]
  have hquot : 4 * Real.sin x ^ 2 / (4 * Real.cos x ^ 2) = Real.tan x ^ 2 := by
    rw [Real.tan_eq_sin_div_cos]
    field_simp [hcos_pos.ne']
  have htan_pos : 0 < Real.tan x := by
    rw [Real.tan_eq_sin_div_cos]; exact div_pos hsin_pos hcos_pos
  rw [hquot, Real.log_pow]
  push_cast
  ring

private lemma cosine_series_tendsto {x : ℝ} (hx0 : 0 < x) (hx1 : x < Real.pi / 2) :
    Filter.Tendsto
      (fun N : ℕ => ∑ n ∈ Finset.range N, 2 * Real.cos ((4 * (n : ℝ) + 2) * x) / (2 * (n : ℝ) + 1))
      Filter.atTop (nhds (-Real.log (Real.tan x))) := by
  have hsin2_pos : 0 < Real.sin (2 * x) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith)
  have hsin4_pos : 0 < Real.sin (2 * x) ^ 4 := pow_pos hsin2_pos 4
  let rem : ℕ → ℝ → ℝ := fun N r =>
    r ^ (2 * N) *
      (2 * Real.cos ((4 * (N : ℝ) + 2) * x) - 2 * r ^ 2 * Real.cos ((4 * (N : ℝ) - 2) * x)) /
      (1 - 2 * r ^ 2 * Real.cos (4 * x) + r ^ 4)
  have hsum_int : ∀ N : ℕ,
      (∑ n ∈ Finset.range N, 2 * Real.cos ((4 * (n : ℝ) + 2) * x) / (2 * (n : ℝ) + 1)) =
        (-Real.log (Real.tan x)) - ∫ r in (0 : ℝ)..1, rem N r := by
    intro N
    have hterm_int : ∀ n : ℕ,
        2 * Real.cos ((4 * (n : ℝ) + 2) * x) / (2 * (n : ℝ) + 1) =
          ∫ r in (0 : ℝ)..1, 2 * r ^ (2 * n) * Real.cos ((4 * (n : ℝ) + 2) * x) := by
      intro n
      have hrew : (fun r : ℝ => 2 * r ^ (2 * n) * Real.cos ((4 * (n : ℝ) + 2) * x)) =
          fun r : ℝ => (2 * Real.cos ((4 * (n : ℝ) + 2) * x)) * r ^ (2 * n) := by
        ext r; ring
      rw [hrew, intervalIntegral.integral_const_mul, integral_r_pow_even n]
      ring
    have hfin_int :
        (∑ n ∈ Finset.range N, 2 * Real.cos ((4 * (n : ℝ) + 2) * x) / (2 * (n : ℝ) + 1)) =
          ∫ r in (0 : ℝ)..1,
            ∑ n ∈ Finset.range N, 2 * r ^ (2 * n) * Real.cos ((4 * (n : ℝ) + 2) * x) := by
      induction N with
      | zero => simp
      | succ m ihm =>
        rw [Finset.sum_range_succ, ihm, hterm_int m]
        have hint1 : IntervalIntegrable
            (fun r : ℝ => ∑ n ∈ Finset.range m, 2 * r ^ (2 * n) * Real.cos ((4 * (n : ℝ) + 2) * x))
            MeasureTheory.volume 0 1 :=
          (continuous_finsetSum _ (fun k _ =>
            (continuous_const.mul (continuous_pow (2 * k))).mul continuous_const)).intervalIntegrable 0 1
        have hint2 : IntervalIntegrable
            (fun r : ℝ => 2 * r ^ (2 * m) * Real.cos ((4 * (m : ℝ) + 2) * x))
            MeasureTheory.volume 0 1 :=
          ((continuous_const.mul (continuous_pow (2 * m))).mul continuous_const).intervalIntegrable 0 1
        rw [← intervalIntegral.integral_add hint1 hint2]
        refine intervalIntegral.integral_congr (fun r _ => (Finset.sum_range_succ _ m).symm)
    rw [hfin_int, ← integral_rational_kernel hx0 hx1]
    have hcongr :
        (∫ r in (0 : ℝ)..1,
          ∑ n ∈ Finset.range N, 2 * r ^ (2 * n) * Real.cos ((4 * (n : ℝ) + 2) * x)) =
        ∫ r in (0 : ℝ)..1,
          (2 * (1 - r ^ 2) * Real.cos (2 * x) / (1 - 2 * r ^ 2 * Real.cos (4 * x) + r ^ 4) -
            rem N r) := by
      refine intervalIntegral.integral_congr (fun r _ => ?_)
      have ⟨_, _, _, hden4⟩ := denom_factor_and_pos hx0 hx1 r
      have hden_pos : 0 < 1 - 2 * r ^ 2 * Real.cos (4 * x) + r ^ 4 :=
        lt_of_lt_of_le hsin4_pos hden4
      have hgeom := real_cos_geom_sum x r N
      dsimp [rem]
      rw [← sub_div, eq_div_iff hden_pos.ne', mul_comm]
      exact hgeom
    have hint_k : IntervalIntegrable
        (fun r : ℝ => 2 * (1 - r ^ 2) * Real.cos (2 * x) / (1 - 2 * r ^ 2 * Real.cos (4 * x) + r ^ 4))
        MeasureTheory.volume 0 1 := by
      refine ContinuousOn.intervalIntegrable_of_Icc zero_le_one (fun r _ => ?_)
      have ⟨_, _, _, hden4⟩ := denom_factor_and_pos hx0 hx1 r
      have hden_pos : 0 < 1 - 2 * r ^ 2 * Real.cos (4 * x) + r ^ 4 :=
        lt_of_lt_of_le hsin4_pos hden4
      exact (((continuousAt_const.mul (continuousAt_const.sub (continuousAt_id.pow 2))).mul
        continuousAt_const).div
        ((continuousAt_const.sub ((continuousAt_const.mul (continuousAt_id.pow 2)).mul
          continuousAt_const)).add (continuousAt_id.pow 4))
        hden_pos.ne').continuousWithinAt
    have hint_rem : IntervalIntegrable (rem N) MeasureTheory.volume 0 1 := by
      refine ContinuousOn.intervalIntegrable_of_Icc zero_le_one (fun r _ => ?_)
      have ⟨_, _, _, hden4⟩ := denom_factor_and_pos hx0 hx1 r
      have hden_pos : 0 < 1 - 2 * r ^ 2 * Real.cos (4 * x) + r ^ 4 :=
        lt_of_lt_of_le hsin4_pos hden4
      exact (((continuousAt_id.pow (2 * N)).mul
        (continuousAt_const.sub ((continuousAt_const.mul (continuousAt_id.pow 2)).mul
          continuousAt_const))).div
        ((continuousAt_const.sub ((continuousAt_const.mul (continuousAt_id.pow 2)).mul
          continuousAt_const)).add (continuousAt_id.pow 4))
        hden_pos.ne').continuousWithinAt
    rw [hcongr, intervalIntegral.integral_sub hint_k hint_rem]
  have hrem_zero : Filter.Tendsto (fun N : ℕ => ∫ r in (0 : ℝ)..1, rem N r)
      Filter.atTop (nhds 0) := by
    have hmaj : Filter.Tendsto
        (fun N : ℕ => (4 / Real.sin (2 * x) ^ 4) * (1 / (2 * (N : ℝ) + 1)))
        Filter.atTop (nhds 0) := by
      have hat : Filter.Tendsto (fun N : ℕ => 2 * (N : ℝ) + 1) Filter.atTop Filter.atTop :=
        Filter.tendsto_atTop_add_const_right Filter.atTop 1
          (tendsto_natCast_atTop_atTop.const_mul_atTop two_pos)
      have hinv : Filter.Tendsto (fun N : ℕ => 1 / (2 * (N : ℝ) + 1)) Filter.atTop (nhds 0) :=
        (tendsto_inv_atTop_zero.comp hat).congr (fun N => by
          dsimp [Function.comp_apply]; rw [one_div])
      simpa using hinv.const_mul (4 / Real.sin (2 * x) ^ 4)
    refine squeeze_zero_norm (fun N => ?_) hmaj
    have hint_rem_abs : IntervalIntegrable (fun r : ℝ => ‖rem N r‖) MeasureTheory.volume 0 1 := by
      refine ContinuousOn.intervalIntegrable_of_Icc zero_le_one (fun r _ => ?_)
      have ⟨_, _, _, hden4⟩ := denom_factor_and_pos hx0 hx1 r
      have hden_pos : 0 < 1 - 2 * r ^ 2 * Real.cos (4 * x) + r ^ 4 :=
        lt_of_lt_of_le hsin4_pos hden4
      exact ((((continuousAt_id.pow (2 * N)).mul
        (continuousAt_const.sub ((continuousAt_const.mul (continuousAt_id.pow 2)).mul
          continuousAt_const))).div
        ((continuousAt_const.sub ((continuousAt_const.mul (continuousAt_id.pow 2)).mul
          continuousAt_const)).add (continuousAt_id.pow 4))
        hden_pos.ne').norm).continuousWithinAt
    have hint_dom : IntervalIntegrable
        (fun r : ℝ => (4 / Real.sin (2 * x) ^ 4) * r ^ (2 * N))
        MeasureTheory.volume 0 1 :=
      (continuous_const.mul (continuous_pow (2 * N))).intervalIntegrable 0 1
    calc ‖∫ r in (0 : ℝ)..1, rem N r‖
        ≤ ∫ r in (0 : ℝ)..1, ‖rem N r‖ :=
          intervalIntegral.norm_integral_le_integral_norm zero_le_one
      _ ≤ ∫ r in (0 : ℝ)..1, (4 / Real.sin (2 * x) ^ 4) * r ^ (2 * N) := by
          refine intervalIntegral.integral_mono_on zero_le_one hint_rem_abs hint_dom (fun r hr => ?_)
          change ‖r ^ (2 * N) *
            (2 * Real.cos ((4 * (N : ℝ) + 2) * x) - 2 * r ^ 2 * Real.cos ((4 * (N : ℝ) - 2) * x)) /
            (1 - 2 * r ^ 2 * Real.cos (4 * x) + r ^ 4)‖ ≤ _
          rw [norm_div, norm_mul, Real.norm_of_nonneg (pow_nonneg hr.1 (2 * N))]
          have ⟨_, _, _, hden4⟩ := denom_factor_and_pos hx0 hx1 r
          have hden_pos : 0 < 1 - 2 * r ^ 2 * Real.cos (4 * x) + r ^ 4 :=
            lt_of_lt_of_le hsin4_pos hden4
          rw [Real.norm_of_nonneg hden_pos.le]
          have hc_ub : ‖2 * Real.cos ((4 * (N : ℝ) + 2) * x) -
              2 * r ^ 2 * Real.cos ((4 * (N : ℝ) - 2) * x)‖ ≤ 4 := by
            have ht := norm_sub_le (2 * Real.cos ((4 * (N : ℝ) + 2) * x))
              (2 * r ^ 2 * Real.cos ((4 * (N : ℝ) - 2) * x))
            have h1 : ‖2 * Real.cos ((4 * (N : ℝ) + 2) * x)‖ ≤ 2 := by
              rw [norm_mul, Real.norm_of_nonneg two_pos.le, Real.norm_eq_abs]
              nlinarith [Real.abs_cos_le_one ((4 * (N : ℝ) + 2) * x)]
            have hr2 : r ^ 2 ≤ 1 := by nlinarith [hr.1, hr.2]
            have h2 : ‖2 * r ^ 2 * Real.cos ((4 * (N : ℝ) - 2) * x)‖ ≤ 2 := by
              rw [norm_mul, norm_mul, Real.norm_of_nonneg two_pos.le,
                Real.norm_of_nonneg (sq_nonneg r), Real.norm_eq_abs]
              have hc_abs := Real.abs_cos_le_one ((4 * (N : ℝ) - 2) * x)
              have hm1 : 2 * r ^ 2 ≤ 2 := by linarith
              calc 2 * r ^ 2 * |Real.cos ((4 * (N : ℝ) - 2) * x)|
                  ≤ 2 * 1 := mul_le_mul hm1 hc_abs (abs_nonneg _) two_pos.le
                _ = 2 := mul_one 2
            linarith
          have hnum_le : r ^ (2 * N) *
              ‖2 * Real.cos ((4 * (N : ℝ) + 2) * x) - 2 * r ^ 2 * Real.cos ((4 * (N : ℝ) - 2) * x)‖ ≤
              4 * r ^ (2 * N) := by
            nlinarith [pow_nonneg hr.1 (2 * N)]
          calc r ^ (2 * N) *
                ‖2 * Real.cos ((4 * (N : ℝ) + 2) * x) - 2 * r ^ 2 * Real.cos ((4 * (N : ℝ) - 2) * x)‖ /
                (1 - 2 * r ^ 2 * Real.cos (4 * x) + r ^ 4)
              ≤ (4 * r ^ (2 * N)) / Real.sin (2 * x) ^ 4 :=
                div_le_div₀ (mul_nonneg (by norm_num) (pow_nonneg hr.1 (2 * N))) hnum_le hsin4_pos hden4
            _ = (4 / Real.sin (2 * x) ^ 4) * r ^ (2 * N) := by ring
      _ = (4 / Real.sin (2 * x) ^ 4) * (1 / (2 * (N : ℝ) + 1)) := by
          rw [intervalIntegral.integral_const_mul, integral_r_pow_even N]
  have ht : Filter.Tendsto
      (fun N : ℕ => (-Real.log (Real.tan x)) - ∫ r in (0 : ℝ)..1, rem N r)
      Filter.atTop (nhds (-Real.log (Real.tan x))) := by
    simpa using tendsto_const_nhds.sub hrem_zero
  exact ht.congr (fun N => (hsum_int N).symm)

private lemma summable_sine_series (x : ℝ) :
    Summable (fun n : ℕ => Real.sin ((4 * (n : ℝ) + 2) * x) / (2 * (n : ℝ) + 1) ^ 2) := by
  have hp : Summable (fun n : ℕ => ((n : ℝ) ^ 2)⁻¹) :=
    Real.summable_nat_pow_inv.mpr (by omega : 1 < 2)
  have hp1 : Summable (fun n : ℕ => (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹) :=
    (summable_nat_add_iff 1).mpr hp
  refine Summable.of_norm_bounded hp1 (fun n => ?_)
  rw [norm_div, Real.norm_eq_abs, Real.norm_of_nonneg (sq_nonneg _)]
  have h1 : |Real.sin ((4 * (n : ℝ) + 2) * x)| ≤ 1 := Real.abs_sin_le_one _
  have h2 : (((n + 1 : ℕ) : ℝ) ^ 2) ≤ (2 * (n : ℝ) + 1) ^ 2 := by
    push_cast
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    nlinarith
  have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) ^ 2 := by positivity
  rw [← one_div]
  exact div_le_div₀ zero_le_one h1 hpos h2

end Eq1723Helpers

theorem solution (x : ℝ) (hx0 : 0 < x) (hx1 : x < Real.pi / 2) :
    HasSum (fun n : ℕ => Real.sin ((4 * (n : ℝ) + 2) * x) / (2 * (n : ℝ) + 1) ^ 2)
      (arctanIntegral (Real.tan x) - x * Real.log (Real.tan x)) := by
  rw [(summable_sine_series x).hasSum_iff_tendsto_nat]
  have hcos_t := cosine_series_tendsto hx0 hx1
  have hrl_t := riemann_lebesgue_psiSin hx0 hx1
  have hrhs_t : Filter.Tendsto
      (fun N : ℕ => arctanIntegral (Real.tan x) +
        x * (∑ n ∈ Finset.range N, 2 * Real.cos ((4 * (n : ℝ) + 2) * x) / (2 * (n : ℝ) + 1)) -
        ∫ y in (0 : ℝ)..x, psiSin y * Real.cos (4 * (N : ℝ) * y))
      Filter.atTop (nhds (arctanIntegral (Real.tan x) - x * Real.log (Real.tan x))) := by
    have h := ((tendsto_const_nhds (x := arctanIntegral (Real.tan x))).add
      (hcos_t.const_mul x)).sub hrl_t
    have hlim : arctanIntegral (Real.tan x) + x * (-Real.log (Real.tan x)) - 0 =
        arctanIntegral (Real.tan x) - x * Real.log (Real.tan x) := by ring
    rwa [hlim] at h
  refine hrhs_t.congr (fun N => ?_)
  have hp := partial_identity hx0 hx1 N
  linarith
