-- Prove2me | solution 1 for CorreaThreshold.Adaptive.n_gamma_one_le_beta
-- status  : ACCEPTED   (prove)
-- author  : @Helton
-- created : 2026-11-30T06:07:24.840583+00:00
-- url     : https://prove2.me/submissions/87c4f1d6-4056-4821-91d3-1a635d4d758b


import Definitions.hex_d5.hex_0b.Def_CorreaThreshold_Adaptive_Setting
import Theorems.hex_4d.hex_d9.Thm_CorreaThreshold_Adaptive_lemma_7

open CorreaThreshold.Adaptive MeasureTheory Set Filter
open scoped Topology

private noncomputable def speed (β u : ℝ) : ℝ := u * (1 - Real.log u) + (β - 1)

private theorem continuous_speed (β : ℝ) : Continuous (speed β) := by
  have h : speed β = id - (fun u => u * Real.log u) + fun _ => β - 1 := by
    ext u
    simp only [speed, Pi.add_apply, Pi.sub_apply, id_eq, mul_sub, mul_one]
  rw [h]
  exact (continuous_id.sub Real.continuous_mul_log).add continuous_const

private theorem speed_pos {β : ℝ} (hβ : 1 < β) {u : ℝ} (hu : u ∈ Icc 0 1) :
    0 < speed β u := by
  have hlog := Real.log_nonpos hu.1 hu.2
  have hprod := mul_nonneg hu.1 (show 0 ≤ 1 - Real.log u by linarith)
  dsimp [speed]
  linarith

private theorem integral_speed (β : ℝ) : (∫ u in (0 : ℝ)..1, speed β u) = β - 1 / 4 := by
  let F (u : ℝ) := (3 / 4 : ℝ) * u ^ 2 -
    (1 / 2 : ℝ) * (u * (u * Real.log u)) + (β - 1) * u
  have hc : Continuous F :=
    ((continuous_id.pow 2).const_mul _ |>.sub
      ((continuous_id.mul Real.continuous_mul_log).const_mul _)).add (continuous_id.const_mul _)
  have hder (u : ℝ) (hu : u ∈ Ioo (0 : ℝ) 1) : HasDerivAt F (speed β u) u := by
    have h1 := ((hasDerivAt_id u).pow 2).const_mul (3 / 4 : ℝ)
    have h2 := ((hasDerivAt_id u).mul (Real.hasDerivAt_mul_log hu.1.ne')).const_mul (1 / 2 : ℝ)
    have h3 := (hasDerivAt_id u).const_mul (β - 1)
    have h := (h1.sub h2).add h3
    convert h using 1 <;> first | rfl | (simp only [id_eq, Nat.cast_ofNat, pow_one, mul_one, speed]; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hc.continuousOn hder
    ((continuous_speed β).intervalIntegrable 0 1)]
  simp [F]
  ring

private theorem beta_lower (β : ℝ) (hβ : 1 < β)
    (hIntegral : (∫ u in (0 : ℝ)..1, 1 / speed β u) = 1) : 5 / 4 < β := by
  let g (u : ℝ) := 1 / speed β u
  let h (u : ℝ) := (speed β u - 1) ^ 2 / speed β u
  have cg : ContinuousOn g (Icc 0 1) :=
    continuousOn_const.div (continuous_speed β).continuousOn (fun u hu => (speed_pos hβ hu).ne')
  have ch : ContinuousOn h (Icc 0 1) :=
    (((continuous_speed β).continuousOn.sub continuousOn_const).pow 2).div
      (continuous_speed β).continuousOn (fun u hu => (speed_pos hβ hu).ne')
  have hnonneg (u : ℝ) (hu : u ∈ Icc 0 1) : 0 ≤ h u :=
    div_nonneg (sq_nonneg _) (speed_pos hβ hu).le
  have hone : 0 < h 1 := by
    dsimp [h, speed]
    simp only [Real.log_one, sub_zero, one_mul]
    apply div_pos (sq_pos_of_pos (by linarith)) (by linarith)
  have hpos : 0 < ∫ u in (0 : ℝ)..1, h u := by
    apply intervalIntegral.integral_pos zero_lt_one ch (fun u hu => hnonneg u ⟨hu.1.le, hu.2⟩)
    exact ⟨1, ⟨zero_le_one, le_rfl⟩, hone⟩
  have heq (u : ℝ) (hu : u ∈ uIcc (0 : ℝ) 1) :
      h u = speed β u - 2 + g u := by
    have hn := (speed_pos hβ (by simpa only [uIcc_of_le zero_le_one] using hu)).ne'
    dsimp [h, g]
    field_simp [hn]
    ring
  rw [intervalIntegral.integral_congr heq] at hpos
  have hgint : IntervalIntegrable g volume 0 1 :=
    cg.intervalIntegrable_of_Icc zero_le_one
  have hFint : IntervalIntegrable (speed β) volume 0 1 :=
    (continuous_speed β).intervalIntegrable 0 1
  have hint : (∫ u in (0 : ℝ)..1, g u) = 1 := hIntegral
  rw [intervalIntegral.integral_add (hFint.sub intervalIntegrable_const) hgint,
    intervalIntegral.integral_sub hFint intervalIntegrable_const,
    integral_speed, intervalIntegral.integral_const, hint] at hpos
  simp at hpos
  linarith

private theorem ode_from_integral (β : ℝ) (hβ : 1 < β)
    (hIntegral : (∫ u in (0 : ℝ)..1, 1 / speed β u) = 1) :
    ∃ y : ℝ → ℝ, IsODESol β y 1 ∧ y 1 = 0 := by
  let clamp (u : ℝ) := max 0 (min u 1)
  have hclamp (u : ℝ) : clamp u ∈ Icc 0 1 :=
    ⟨le_max_left .., max_le zero_le_one (min_le_right ..)⟩
  have hclamp_eq {u : ℝ} (hu : u ∈ Icc 0 1) : clamp u = u := by
    dsimp [clamp]
    rw [min_eq_left hu.2, max_eq_right hu.1]
  let g (u : ℝ) := 1 / speed β (clamp u)
  have hgpos (u : ℝ) : 0 < g u := one_div_pos.mpr (speed_pos hβ (hclamp u))
  have hgc : Continuous g := continuous_const.div
    ((continuous_speed β).comp (continuous_const.max (continuous_id.min continuous_const)))
    (fun u => (speed_pos hβ (hclamp u)).ne')
  let I (u : ℝ) := ∫ s in u..1, g s
  have hI (u : ℝ) : HasDerivAt I (-g u) u :=
    intervalIntegral.integral_hasDerivAt_left (hgc.intervalIntegrable u 1)
      hgc.stronglyMeasurable.stronglyMeasurableAtFilter hgc.continuousAt
  have hIc : Continuous I := continuous_iff_continuousAt.mpr (fun u => (hI u).continuousAt)
  have hanti : StrictAnti I := strictAnti_of_deriv_neg (fun u => by
    rw [(hI u).deriv]
    exact neg_neg_of_pos (hgpos u))
  have h0 : I 0 = 1 := by
    change (∫ s in (0 : ℝ)..1, g s) = 1
    calc
      _ = ∫ s in (0 : ℝ)..1, 1 / speed β s := by
        apply intervalIntegral.integral_congr
        intro s hs
        rw [uIcc_of_le zero_le_one] at hs
        simp only [g, hclamp_eq hs]
      _ = 1 := hIntegral
  have h1 : I 1 = 0 := intervalIntegral.integral_same
  have hleft (u : ℝ) (hu : u ≤ 0) : I u = 1 + (-u) * (1 / (β - 1)) := by
    change (∫ s in u..1, g s) = _
    rw [← intervalIntegral.integral_add_adjacent_intervals (hgc.intervalIntegrable u 0)
      (hgc.intervalIntegrable 0 1), show (∫ s in (0 : ℝ)..1, g s) = 1 from h0]
    have he : (∫ s in u..(0 : ℝ), g s) = ∫ _ in u..(0 : ℝ), 1 / (β - 1) := by
      apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_le hu] at hs
      have h : clamp s = 0 := by dsimp [clamp]; rw [max_eq_left ((min_le_left ..).trans hs.2)]
      simp [g, h, speed]
    rw [he, intervalIntegral.integral_const]
    simp [add_comm]
  have hright (u : ℝ) (hu : 1 ≤ u) : I u = (1 - u) * (1 / β) := by
    change (∫ s in u..1, g s) = _
    have he : (∫ s in u..1, g s) = ∫ _ in u..1, 1 / β := by
      apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_ge hu] at hs
      have h : clamp s = 1 := by dsimp [clamp]; rw [min_eq_right hs.1, max_eq_right zero_le_one]
      simp [g, h, speed]
    rw [he, intervalIntegral.integral_const]
    rfl
  have hsurj : Function.Surjective I := by
    intro t
    let l := -((|t| + 1) * (β - 1))
    let r := 1 + (|t| + 1) * β
    have hP : 0 < |t| + 1 := by positivity
    have hl : l ≤ 0 := neg_nonpos.mpr (mul_nonneg hP.le (by linarith))
    have hr : 1 ≤ r := le_add_of_nonneg_right (mul_nonneg hP.le (by linarith))
    have hL : I l = |t| + 2 := by
      rw [hleft l hl]
      dsimp [l]
      field_simp [show β - 1 ≠ 0 by linarith]
      ring
    have hR : I r = -(|t| + 1) := by
      rw [hright r hr]
      dsimp [r]
      field_simp [show β ≠ 0 by linarith]
      ring
    have ht : t ∈ Icc (I r) (I l) := by
      rw [hL, hR]
      exact ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩
    obtain ⟨u, _, hu⟩ := intermediate_value_Icc' (hl.trans (zero_le_one.trans hr))
      hIc.continuousOn ht
    exact ⟨u, hu⟩
  let y := Function.surjInv hsurj
  have hy (t : ℝ) : I (y t) = t := Function.rightInverse_surjInv hsurj t
  have hySurj : Function.Surjective y := by
    intro u
    exact ⟨I u, hanti.injective (hy (I u))⟩
  have hyAnti : StrictAnti y := by
    intro s t hst
    by_contra! h
    have hh := hanti.antitone h
    rw [hy, hy] at hh
    exact (not_le_of_gt hst) hh
  have hyCont : Continuous y := by
    have hmono : Monotone (fun t => -y t) := fun _ _ h => neg_le_neg (hyAnti.antitone h)
    have hsurjNeg : Function.Surjective (fun t => -y t) := by
      intro t
      obtain ⟨s, hs⟩ := hySurj (-t)
      exact ⟨s, by change -y s = t; rw [hs, neg_neg]⟩
    have hc := (hmono.continuous_of_surjective hsurjNeg).neg
    have he : (-(fun t => -y t)) = y := by funext t; exact neg_neg _
    rw [he] at hc
    exact hc
  have hy0 : y 0 = 1 := hanti.injective ((hy 0).trans h1.symm)
  have hy1 : y 1 = 0 := hanti.injective ((hy 1).trans h0.symm)
  refine ⟨y, ⟨hyCont.continuousOn, hy0, ?_, ?_⟩, hy1⟩
  · intro t ht
    have ht' : y t ∈ Icc 0 1 := by
      exact ⟨by simpa only [hy1] using hyAnti.antitone ht.2.le,
        by simpa only [hy0] using hyAnti.antitone ht.1⟩
    have hd := (hI (y t)).of_local_left_inverse hyCont.continuousAt
      (neg_ne_zero.mpr (hgpos _).ne') (Eventually.of_forall hy)
    have he : (-g (y t))⁻¹ = y t * (Real.log (y t) - 1) - (β - 1) := by
      simp only [g, hclamp_eq ht', inv_neg, one_div, inv_inv, speed]
      ring
    rw [← he]
    exact hd.hasDerivWithinAt
  · intro t ht
    exact ⟨by simpa only [hy1] using hyAnti ht.2,
      by simpa only [hy0] using hyAnti.antitone ht.1⟩

private theorem recurrence_agrees {n : ℕ} (hn : 2 ≤ n) (x : ℕ → ℝ)
    (hx0 : x 0 = 1) (hxpos : ∀ i ∈ Finset.Icc 1 (n - 1), 0 < x i)
    (h8 : ∀ i ∈ Finset.Icc 1 (n - 1),
        x (i - 1) ^ n / n - x i ^ n / n =
          x i ^ (n - 1) / ((n : ℝ) - 1) - x (i + 1) ^ (n - 1) / ((n : ℝ) - 1)) :
    ∀ i ≤ n, wseq n (x 1) i = x i ^ (n - 1) := by
  have hnR : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hn0 : (n : ℝ) ≠ 0 := by linarith
  have hn1 : (n : ℝ) - 1 ≠ 0 := by linarith
  have hstep (i : ℕ) (hi : i < n) :
      x (i + 1) ^ (n - 1) =
        ((n : ℝ) - 1) / n * x i ^ n + x 1 ^ (n - 1) - ((n : ℝ) - 1) / n := by
    induction i with
    | zero => simp [hx0]
    | succ i ih =>
      have h := h8 (i + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      have ih' := ih (by omega)
      rw [Nat.add_sub_cancel] at h
      have he : x (i + 1 + 1) ^ (n - 1) =
          x (i + 1) ^ (n - 1) - ((n : ℝ) - 1) / n * (x i ^ n - x (i + 1) ^ n) := by
        field_simp [hn0, hn1] at h ⊢
        linear_combination h
      rw [he, ih']
      ring
  have hp (u : ℝ) (hu : 0 ≤ u) :
      (u ^ (n - 1)) ^ ((n : ℝ) / ((n : ℝ) - 1)) = u ^ n := by
    rw [← Real.rpow_natCast u (n - 1), ← Real.rpow_mul hu, ← Real.rpow_natCast u n]
    congr 1
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    field_simp [hn1]
  intro i hi
  induction i with
  | zero => simp [wseq, hx0]
  | succ i ih =>
    cases i with
    | zero => rfl
    | succ j =>
      have hu := hxpos (j + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      rw [wseq, ih (by omega), max_eq_left (pow_nonneg hu.le _), hp _ hu.le]
      exact (hstep (j + 1) (by omega)).symm

theorem solution {n : ℕ} (hn : 2 ≤ n) (β : ℝ) (hβ1 : 1 < β)
    (hβ : ∫ y in (0 : ℝ)..1, 1 / (y * (1 - Real.log y) + (β - 1)) = 1)
    (x : ℕ → ℝ) (hx0 : x 0 = 1) (hxn : x n = 0) (hxpos : ∀ i ∈ Finset.Icc 1 (n - 1), 0 < x i)
    (h8 : ∀ i ∈ Finset.Icc 1 (n - 1),
        x (i - 1) ^ n / n - x i ^ n / n =
          x i ^ (n - 1) / ((n : ℝ) - 1) - x (i + 1) ^ (n - 1) / ((n : ℝ) - 1)) :
    (n : ℝ) * (1 - x 1 ^ (n - 1)) ≤ β := by
  by_contra! h
  have hb := beta_lower β hβ1 hβ
  obtain ⟨y, hy, hy1⟩ := ode_from_integral β hβ1 hβ
  have hnR : (0 : ℝ) < n := by positivity
  have hx1 := hxpos 1 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
  have hh : x 1 ^ (n - 1) < 1 - β / n := by
    have hh' := (div_lt_iff₀ hnR).2 (show β < (1 - x 1 ^ (n - 1)) * n by rwa [mul_comm])
    linarith
  have hc := lemma_7 hn β hb y hy (x 1) hx1.le hh n (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
  rw [recurrence_agrees hn x hx0 hxpos h8 n le_rfl, div_self hnR.ne', hy1, hxn, zero_pow (by omega)] at hc
  exact (lt_irrefl _ hc)

