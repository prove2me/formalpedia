-- Prove2me | solution 1 for StationaryBipMatching.lemma_3_5
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T04:13:50.767457+00:00
-- url     : https://prove2.me/submissions/48df526b-491a-49b5-b3f1-d918a200aa5a

import Theorems.hex_36.hex_f0.Thm_StationaryBipMatching_stationary_reward_from_tails
import Theorems.hex_57.hex_7b.Thm_StationaryBipMatching_poisson_two_weight_bound
import Theorems.hex_2d.hex_32.Thm_StationaryBipMatching_proposal_tail_fixed_state
import Theorems.hex_da.hex_80.Thm_StationaryBipMatching_online_type_gain_bound
import Theorems.hex_3e.hex_f4.Thm_StationaryBipMatching_proposal_dominance

open Real

namespace OBS

lemma chord {σ a : ℝ} (ha : 0 < a) (h0 : 0 ≤ σ) (h1 : σ ≤ a) :
    exp (-σ) ≤ (1 - σ / a) + σ / a * exp (-a) := by
  have hθ0 : 0 ≤ σ / a := div_nonneg h0 ha.le
  have hθ1 : σ / a ≤ 1 := (div_le_one ha).mpr h1
  have h := convexOn_exp.2 (Set.mem_univ (-a)) (Set.mem_univ 0) hθ0 (sub_nonneg.mpr hθ1)
    (by ring : σ / a + (1 - σ / a) = 1)
  simp only [smul_eq_mul, mul_zero, add_zero, exp_zero, mul_one] at h
  have e : σ / a * -a = -σ := by field_simp
  rw [e] at h
  linarith

lemma e_bounds : (2.7 : ℝ) < exp 1 ∧ exp 1 < 2.72 := by
  constructor
  · have := Real.exp_one_gt_d9; linarith
  · have := Real.exp_one_lt_d9; linarith

/-- Concavity bound with a slack: for `σ ≤ 1 - d`, `d ∈ [0, 1/4]`. -/
lemma L1 {σ d : ℝ} (hd0 : 0 ≤ d) (hd : d ≤ 1 / 4) (h0 : 0 ≤ σ) (h1 : σ ≤ 1 - d) :
    (1 - 1 / exp 1 + d / 20) * σ ≤ 1 - exp (-σ) := by
  have ha : 0 < 1 - d := by linarith
  have hc := chord ha h0 h1
  -- exp(-(1-d)) = exp(-1) * exp d ≤ exp(-1) (1 + d + d^2)
  have hed : exp d ≤ 1 + d + d ^ 2 := by
    have := Real.abs_exp_sub_one_sub_id_le (x := d) (by rw [abs_of_nonneg hd0]; linarith)
    have := (abs_le.mp this).2
    linarith
  have hE : exp (-(1 - d)) = exp d / exp 1 := by
    rw [show -(1 - d) = d - 1 by ring, Real.exp_sub]
  obtain ⟨e1, e2⟩ := e_bounds
  have hpos : 0 < exp 1 := exp_pos 1
  -- key: (1 - exp(-(1-d))) ≥ (1-d) * (1 - 1/e + d/20)
  have key : (1 - d) * (1 - 1 / exp 1 + d / 20) ≤ 1 - exp (-(1 - d)) := by
    rw [hE]
    have h1e : 1 / exp 1 ≤ 1 / 2.7 := one_div_le_one_div_of_le (by norm_num) e1.le
    have : exp d / exp 1 ≤ (1 + d + d ^ 2) / exp 1 := div_le_div_of_nonneg_right hed hpos.le
    have h2 : (1 + d + d ^ 2) / exp 1 = (1 + d + d ^ 2) * (1 / exp 1) := by ring
    have h3 : (1 - d) * (1 - 1 / exp 1 + d / 20) = (1 - d) * (1 + d / 20) - (1 - d) * (1 / exp 1) := by ring
    rw [h3]
    nlinarith [mul_le_mul_of_nonneg_left h1e (by nlinarith : (0:ℝ) ≤ 1 + d + d ^ 2 - (1 - d)),
      one_div_pos.mpr hpos]
  have hσa : 0 ≤ σ / (1 - d) := div_nonneg h0 ha.le
  have : σ / (1 - d) * ((1 - d) * (1 - 1 / exp 1 + d / 20)) ≤ σ / (1 - d) * (1 - exp (-(1 - d))) :=
    mul_le_mul_of_nonneg_left key hσa
  have e3 : σ / (1 - d) * ((1 - d) * (1 - 1 / exp 1 + d / 20)) = (1 - 1 / exp 1 + d / 20) * σ := by
    field_simp
  nlinarith

/-- The per-threshold inequality behind Observations 3.1 and 3.3 (Claim D.1). -/
lemma case13 {σ t δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 2) (ht0 : 0 ≤ t) (htσ : t ≤ σ) (hσ1 : σ ≤ 1)
    (hgap : σ - t ≤ 1 - δ) :
    (1 - 1 / exp 1 + δ ^ 4 / 200) * σ ≤
      1 - (1 + δ / (1 - δ) * t) * exp (-(σ + δ / (1 - δ) * t)) := by
  have h1d : 0 < 1 - δ := by linarith
  set u := δ / (1 - δ) * t with hu
  have hu0 : 0 ≤ u := mul_nonneg (div_nonneg hδ0.le h1d.le) ht0
  rw [neg_add, Real.exp_add]
  have hσ0 : 0 ≤ σ := ht0.trans htσ
  have hδ4 : δ ^ 4 ≤ δ := by
    have : δ ^ 4 ≤ δ ^ 1 := pow_le_pow_of_le_one hδ0.le (by linarith) (by norm_num)
    simpa using this
  have hue : (1 + u) * exp (-u) ≤ 1 := by
    have := Real.add_one_le_exp u
    rw [Real.exp_neg]
    rw [mul_inv_le_iff₀ (exp_pos u)]; linarith
  by_cases hb : σ ≤ 1 - δ / 2
  · have hL := L1 (d := δ / 2) (by linarith) (by linarith) hσ0 hb
    have : (1 + u) * (exp (-σ) * exp (-u)) ≤ exp (-σ) := by
      have := mul_le_mul_of_nonneg_left hue (exp_pos (-σ)).le
      linarith [show (1 + u) * (exp (-σ) * exp (-u)) = exp (-σ) * ((1 + u) * exp (-u)) by ring]
    have hcoef : δ ^ 4 / 200 ≤ δ / 2 / 20 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right hcoef hσ0]
  · push Not at hb
    have ht2 : δ / 2 ≤ t := by linarith
    have hu1 : δ ^ 2 / 2 ≤ u := by
      rw [hu]
      have : δ ≤ δ / (1 - δ) := by
        rw [le_div_iff₀ h1d]; nlinarith
      nlinarith [div_nonneg hδ0.le h1d.le]
    have hu2 : u ≤ 1 := by
      rw [hu]
      have : δ / (1 - δ) ≤ 1 := by rw [div_le_one h1d]; linarith
      nlinarith [div_nonneg hδ0.le h1d.le]
    -- (1+u) e^{-u} ≤ 1 - u^2/2 e^{-u}
    have hq : (1 + u) * exp (-u) ≤ 1 - u ^ 2 / 2 * exp (-u) := by
      have h3 : 1 + u + u ^ 2 / 2 ≤ exp u := by
        have := Real.sum_le_exp_of_nonneg hu0 3
        simpa [Finset.sum_range_succ, Nat.factorial] using this
      have hpos := exp_pos u
      rw [Real.exp_neg]
      have : (1 + u) * (exp u)⁻¹ + u ^ 2 / 2 * (exp u)⁻¹ = (1 + u + u ^ 2 / 2) * (exp u)⁻¹ := by ring
      have h4 : (1 + u + u ^ 2 / 2) * (exp u)⁻¹ ≤ 1 := by
        rw [mul_inv_le_iff₀ hpos]; linarith
      linarith
    obtain ⟨e1, e2⟩ := e_bounds
    have hem1 : exp (-1) ≤ exp (-u) := Real.exp_le_exp.mpr (by linarith)
    have hems : exp (-1) ≤ exp (-σ) := Real.exp_le_exp.mpr (by linarith)
    have he1 : exp (-1) = 1 / exp 1 := by rw [Real.exp_neg]; ring
    have hinv : 1 / 2.72 ≤ 1 / exp 1 := one_div_le_one_div_of_le (exp_pos 1) e2.le
    have hu4 : δ ^ 4 / 4 ≤ u ^ 2 := by nlinarith
    -- e^{-σ} u^2/2 e^{-u} ≥ e^{-2} δ^4 / 8
    have hA : exp (-σ) * (u ^ 2 / 2 * exp (-u)) ≥ (1 / exp 1) * ((δ ^ 4 / 8) * (1 / exp 1)) := by
      rw [← he1]
      apply mul_le_mul hems _ (by positivity) (exp_pos _).le
      apply mul_le_mul (by linarith) hem1 (exp_pos _).le (by positivity)
    have hchord := chord (a := 1) one_pos hσ0 hσ1
    simp only [div_one] at hchord
    rw [he1] at hchord
    have hmain : (1 + u) * (exp (-σ) * exp (-u)) ≤ exp (-σ) - exp (-σ) * (u ^ 2 / 2 * exp (-u)) := by
      have := mul_le_mul_of_nonneg_left hq (exp_pos (-σ)).le
      nlinarith
    have hc2 : δ ^ 4 / 200 ≤ (1 / exp 1) * ((δ ^ 4 / 8) * (1 / exp 1)) := by
      have hE2 : (1 / 2.72 : ℝ) * (1 / 2.72) ≤ (1 / exp 1) * (1 / exp 1) :=
        mul_le_mul hinv hinv (by norm_num) (by positivity)
      have h0 : 0 ≤ δ ^ 4 := by positivity
      have e : (1 / exp 1) * ((δ ^ 4 / 8) * (1 / exp 1)) = δ ^ 4 / 8 * ((1 / exp 1) * (1 / exp 1)) := by ring
      rw [e]
      have := mul_le_mul_of_nonneg_left hE2 (by positivity : (0:ℝ) ≤ δ ^ 4 / 8)
      have hn : δ ^ 4 / 200 ≤ δ ^ 4 / 8 * ((1 / 2.72 : ℝ) * (1 / 2.72)) := by
        rw [show δ ^ 4 / 8 * ((1 / 2.72 : ℝ) * (1 / 2.72)) = δ ^ 4 * (1 / (8 * 2.72 * 2.72)) by ring]
        rw [show δ ^ 4 / 200 = δ ^ 4 * (1 / 200) by ring]
        exact mul_le_mul_of_nonneg_left (by norm_num) h0
      linarith
    have hfin : δ ^ 4 / 200 * σ ≤ δ ^ 4 / 200 := by
      have := mul_le_mul_of_nonneg_left hσ1 (by positivity : (0:ℝ) ≤ δ ^ 4 / 200)
      linarith
    have hexpand : (1 - 1 / exp 1 + δ ^ 4 / 200) * σ = σ - σ * (1 / exp 1) + δ ^ 4 / 200 * σ := by ring
    rw [hexpand]
    linarith

end OBS


open Finset

namespace OBS

/-- The threshold `w*` of the proof of Observation 3.2. -/
lemma wstar {m : ℕ} (x r : Fin m → ℝ) (hx : ∀ i, 0 ≤ x i) (hr : ∀ i, 0 ≤ r i) {ε : ℝ}
    (hε0 : 0 < ε) (hε : ε ≤ 1 / 2)
    (h : ∀ w : ℝ, 0 ≤ w →
      ∑ i ∈ univ.filter (fun i => w ≤ r i ∧ r i ≤ w * (1 + ε)), x i * r i < (1 - ε) * ∑ i, x i * r i) :
    ∃ ws : ℝ, 0 ≤ ws ∧ (∑ i ∈ univ.filter (fun i => ws < r i), x i ≤ (1 - ε / 2) * ∑ i, x i) ∧
      ε ^ 2 / 4 * ∑ i, x i * r i ≤ ∑ i, x i * max 0 (r i - ws) := by
  classical
  set LP := ∑ i, x i * r i with hLP
  have hxr : ∀ i, 0 ≤ x i * r i := fun i => mul_nonneg (hx i) (hr i)
  have hLPpos : 0 < LP := by
    have := h 0 le_rfl
    have hnn : 0 ≤ ∑ i ∈ univ.filter (fun i => (0:ℝ) ≤ r i ∧ r i ≤ 0 * (1 + ε)), x i * r i :=
      sum_nonneg fun i _ => hxr i
    nlinarith
  have hne : (univ : Finset (Fin m)).Nonempty := by
    by_contra hc
    rw [not_nonempty_iff_eq_empty] at hc
    have : LP = 0 := by rw [hLP, hc, sum_empty]
    linarith
  let P : ℝ → Prop := fun v => ε / 2 * LP ≤ ∑ i ∈ univ.filter (fun i => r i ≤ v), x i * r i
  obtain ⟨imax, -, himax⟩ := exists_max_image univ r hne
  have hPmax : P (r imax) := by
    show ε / 2 * LP ≤ _
    rw [filter_true_of_mem (fun i _ => himax i (mem_univ i))]
    nlinarith
  set A := univ.filter (fun i => P (r i)) with hA
  have hAne : A.Nonempty := ⟨imax, by simp [hA, hPmax]⟩
  set ws := A.inf' hAne r with hws
  obtain ⟨i0, hi0A, hi0⟩ := exists_mem_eq_inf' hAne r
  have hPws : P ws := by
    rw [hws, hi0]; simpa [hA] using hi0A
  have hws0 : 0 ≤ ws := by rw [hws, hi0]; exact hr i0
  have hwsle : ∀ i, P (r i) → ws ≤ r i := fun i hi => inf'_le _ (by simp [hA, hi])
  -- low part
  have hlow : ∑ i ∈ univ.filter (fun i => r i < ws), x i * r i < ε / 2 * LP := by
    by_cases hl : (univ.filter (fun i => r i < ws)).Nonempty
    · obtain ⟨i1, hi1, hmax1⟩ := exists_max_image _ r hl
      have hi1' : r i1 < ws := (mem_filter.mp hi1).2
      have heq : univ.filter (fun i => r i < ws) = univ.filter (fun i => r i ≤ r i1) := by
        ext i; simp only [mem_filter, mem_univ, true_and]
        constructor
        · intro hi; exact hmax1 i (by simp [hi])
        · intro hi; linarith
      rw [heq]
      by_contra hc; push Not at hc
      have := hwsle i1 hc
      linarith
    · rw [not_nonempty_iff_eq_empty] at hl
      rw [hl, sum_empty]; positivity
  have hmid := h ws hws0
  -- decomposition
  have hdec : LP = ∑ i ∈ univ.filter (fun i => r i < ws), x i * r i +
      ∑ i ∈ univ.filter (fun i => ws ≤ r i ∧ r i ≤ ws * (1 + ε)), x i * r i +
      ∑ i ∈ univ.filter (fun i => ws * (1 + ε) < r i), x i * r i := by
    rw [hLP, ← sum_filter_add_sum_filter_not univ (fun i => r i < ws)]
    rw [add_assoc]; congr 1
    rw [← sum_filter_add_sum_filter_not (univ.filter fun i => ¬ r i < ws) (fun i => r i ≤ ws * (1 + ε))]
    rw [filter_filter, filter_filter]
    congr 1
    · apply sum_congr _ (fun _ _ => rfl); ext i; simp only [mem_filter, mem_univ, true_and]
      constructor <;> intro hh <;> constructor <;> (try push Not at hh ⊢) <;> linarith [hh.1, hh.2]
    · apply sum_congr _ (fun _ _ => rfl); ext i; simp only [mem_filter, mem_univ, true_and]
      constructor
      · intro hh; push Not at hh; linarith [hh.2]
      · intro hh; push Not; constructor <;> nlinarith
  have hhigh : ε / 2 * LP < ∑ i ∈ univ.filter (fun i => ws * (1 + ε) < r i), x i * r i := by
    nlinarith
  refine ⟨ws, hws0, ?_, ?_⟩
  · -- unweighted bound
    set A' := ∑ i ∈ univ.filter (fun i => r i ≤ ws), x i
    set B' := ∑ i ∈ univ.filter (fun i => ¬ r i ≤ ws), x i
    have hAB : ∑ i, x i = A' + B' := (sum_filter_add_sum_filter_not _ _ _).symm
    set a := ∑ i ∈ univ.filter (fun i => r i ≤ ws), x i * r i
    set b := ∑ i ∈ univ.filter (fun i => ¬ r i ≤ ws), x i * r i
    have hab : LP = a + b := (sum_filter_add_sum_filter_not _ _ _).symm
    have ha : a ≤ ws * A' := by
      rw [mul_sum]; apply sum_le_sum; intro i hi
      have := (mem_filter.mp hi).2
      nlinarith [hx i]
    have hb : ws * B' ≤ b := by
      rw [mul_sum]; apply sum_le_sum; intro i hi
      have := (mem_filter.mp hi).2
      push Not at this
      nlinarith [hx i]
    have hPa : ε / 2 * LP ≤ a := hPws
    have hwspos : 0 < ws := by
      rcases hws0.lt_or_eq with h' | h'
      · exact h'
      · exfalso
        have : a ≤ 0 := by rw [← h'] at ha; linarith
        nlinarith
    have hA'0 : 0 ≤ A' := sum_nonneg fun i _ => hx i
    have hB'0 : 0 ≤ B' := sum_nonneg fun i _ => hx i
    have key : ε / 2 * B' ≤ (1 - ε / 2) * A' := by
      have h1 : ε / 2 * b ≤ (1 - ε / 2) * a := by nlinarith
      have h2 : ws * (ε / 2 * B') ≤ ws * ((1 - ε / 2) * A') := by nlinarith
      exact le_of_mul_le_mul_left h2 hwspos
    have hfil : univ.filter (fun i => ws < r i) = univ.filter (fun i => ¬ r i ≤ ws) := by
      ext i; simp
    rw [hfil, hAB]
    linarith
  · calc ε ^ 2 / 4 * LP ≤ ε / 2 * (ε / 2 * LP) := by nlinarith
      _ ≤ ε / 2 * ∑ i ∈ univ.filter (fun i => ws * (1 + ε) < r i), x i * r i := by
          apply mul_le_mul_of_nonneg_left hhigh.le; positivity
      _ = ∑ i ∈ univ.filter (fun i => ws * (1 + ε) < r i), x i * (r i * (ε / 2)) := by
          rw [mul_sum]; apply sum_congr rfl; intro i _; ring
      _ ≤ ∑ i ∈ univ.filter (fun i => ws * (1 + ε) < r i), x i * max 0 (r i - ws) := by
          apply sum_le_sum; intro i hi
          have h1 := (mem_filter.mp hi).2
          apply mul_le_mul_of_nonneg_left _ (hx i)
          apply le_max_of_le_right
          have hq : 0 ≤ (1 + ε) * (r i - ws - r i * (ε / 2)) := by
            have e : (1 + ε) * (r i - ws - r i * (ε / 2)) = (r i - ws * (1 + ε)) + r i * ε * (1 - ε) / 2 := by ring
            rw [e]
            have := mul_nonneg (mul_nonneg (hr i) hε0.le) (by linarith : (0:ℝ) ≤ 1 - ε)
            linarith
          have hp : 0 < 1 + ε := by linarith
          have := nonneg_of_mul_nonneg_right (by linarith [hq] : 0 ≤ (1 + ε) * (r i - ws - r i * (ε / 2))) hp
          nlinarith [(mul_nonneg_iff_of_pos_left hp).mp hq]
      _ ≤ ∑ i, x i * max 0 (r i - ws) :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
            (fun i _ _ => mul_nonneg (hx i) (le_max_left _ _))

end OBS


open StationaryBipMatching DynStochMatching.Reward MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Classical

namespace OBS

lemma abandon_pos {m k : ℕ} (M : Market m k) {x : LPSol m k} (hx : M.onFeasible x) (i : Fin m) :
    0 < x.abandon i := by
  rcases (hx.1.2.2.2 i).lt_or_eq with h | h
  · exact h
  · exfalso
    have hz : ∀ l, x.edge i l = 0 := by
      intro l
      have h3 := hx.2 i l
      rw [← h, zero_div] at h3
      have h4 : x.edge i l ≤ 0 := by
        by_contra hc
        push_neg at hc
        have := div_pos hc (M.onRate_pos l)
        linarith
      exact le_antisymm h4 (hx.1.2.2.1 i l)
    have h1 := hx.1.1 i
    simp only [hz, Finset.sum_const_zero, add_zero] at h1
    rw [← h] at h1
    linarith [M.offRate_pos i]

lemma pOn_nonneg {m k : ℕ} (M : Market m k) {x : LPSol m k} (hx : M.onFeasible x) (i : Fin m)
    (j : Fin k) : 0 ≤ M.pOn x i j :=
  div_nonneg (div_nonneg (hx.1.2.2.1 i j) (M.onRate_pos j).le)
    (div_nonneg (hx.1.2.2.2 i) (M.patience_pos i).le)

lemma pOn_le_one {m k : ℕ} (M : Market m k) {x : LPSol m k} (hx : M.onFeasible x) (i : Fin m)
    (j : Fin k) : M.pOn x i j ≤ 1 :=
  (div_le_one (div_pos (abandon_pos M hx i) (M.patience_pos i))).mpr (hx.2 i j)

lemma pOn_mul {m k : ℕ} (M : Market m k) {x : LPSol m k} (hx : M.onFeasible x) (i : Fin m)
    (j : Fin k) : M.pOn x i j * (x.abandon i / M.patience i) = x.edge i j / M.onRate j := by
  have := abandon_pos M hx i
  have := M.patience_pos i
  have := M.onRate_pos j
  unfold Market.pOn
  field_simp

lemma sum_le_rate {m k : ℕ} (M : Market m k) {x : LPSol m k} (hx : M.onFeasible x) (j : Fin k)
    (U : Finset (Fin m)) : ∑ i ∈ U, x.edge i j ≤ M.onRate j := by
  have h2 := hx.1.2.1 j U
  have := Real.exp_pos (-(∑ i ∈ U, M.offRate i / M.patience i))
  nlinarith [M.onRate_pos j]

lemma lp_nonneg {m k : ℕ} (M : Market m k) {x : LPSol m k} (hx : M.onFeasible x) (j : Fin k) :
    0 ≤ M.lpGainSet x {j} := by
  simp only [Market.lpGainSet, Finset.sum_singleton]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (M.reward_nonneg i j) (hx.1.2.2.1 i j)

lemma expMin_integrable {m : ℕ} (r : Fin m → ℝ≥0) (p : Fin m → ℝ) (hp : ∀ i, 0 ≤ p i)
    (s : Finset (Fin m)) :
    Integrable (fun n : Fin m → ℕ => min 1 (∑ i ∈ s, p i * (n i : ℝ)))
      (Measure.pi fun i => poissonMeasure (r i)) :=
  (integrable_const (1:ℝ)).mono' Measurable.of_discrete.aestronglyMeasurable
    (Filter.Eventually.of_forall fun n => by
      rw [Real.norm_of_nonneg (le_min zero_le_one (Finset.sum_nonneg fun i _ =>
        mul_nonneg (hp i) (Nat.cast_nonneg _)))]
      exact min_le_left _ _)

/-- Pointwise lower bound on `E[min(1, R_j(w))]` from the two-weight Poisson bound. -/
lemma pointwise {m k : ℕ} (M : Market m k) {x : LPSol m k} (hx : M.onFeasible x) (j : Fin k)
    (U S : Finset (Fin m)) (hSU : S ⊆ U) {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 2)
    (hS : ∀ i ∈ S, M.pOn x i j ≤ 1 - δ) (w : ℝ) :
    1 - (1 + δ / (1 - δ) * ∑ i ∈ S.filter (fun i => w ≤ M.reward i j), x.edge i j / M.onRate j) *
        Real.exp (-(∑ i ∈ U.filter (fun i => w ≤ M.reward i j), x.edge i j / M.onRate j +
          δ / (1 - δ) * ∑ i ∈ S.filter (fun i => w ≤ M.reward i j), x.edge i j / M.onRate j)) ≤
      M.expMinR x j w := by
  let r : Fin m → ℝ≥0 := fun i => (x.abandon i / M.patience i).toNNReal
  let p : Fin m → ℝ := fun i => if i ∈ U ∧ w ≤ M.reward i j then M.pOn x i j else 0
  let c : Fin m → ℝ := fun i => if i ∈ S then 1 - δ else 1
  have hr (i : Fin m) : (r i : ℝ) = x.abandon i / M.patience i :=
    Real.coe_toNNReal _ (div_nonneg (hx.1.2.2.2 i) (M.patience_pos i).le)
  have hp : ∀ i, 0 ≤ p i ∧ p i ≤ c i := by
    intro i
    simp only [p, c]
    split_ifs with h1 h2 h2
    · exact ⟨pOn_nonneg M hx i j, hS i h2⟩
    · exact ⟨pOn_nonneg M hx i j, pOn_le_one M hx i j⟩
    · exact ⟨le_rfl, by linarith⟩
    · exact ⟨le_rfl, by linarith⟩
  have hc : ∀ i, 1 / 2 ≤ c i ∧ c i ≤ 1 := by
    intro i; simp only [c]; split_ifs <;> constructor <;> linarith
  have H := poisson_two_weight_bound r p c hp hc
  simp only at H
  have h1d : 0 < 1 - δ := by linarith
  set A : Fin m → ℝ := fun i => if i ∈ U ∧ w ≤ M.reward i j then x.edge i j / M.onRate j else 0
    with hA
  set B : Fin m → ℝ := fun i => if i ∈ S ∧ w ≤ M.reward i j then x.edge i j / M.onRate j else 0
    with hB
  have hs (i : Fin m) : p i * r i / c i = A i + δ / (1 - δ) * B i := by
    simp only [p, c, hr, A, B]
    by_cases hiS : i ∈ S
    · have hiU := hSU hiS
      by_cases hw : w ≤ M.reward i j
      · simp only [hiS, hiU, hw, and_self, if_true]
        rw [pOn_mul M hx]; field_simp; ring
      · simp [hiS, hw]
    · simp only [hiS, if_false, false_and, mul_zero, add_zero, div_one]
      split_ifs
      · rw [pOn_mul M hx]
      · simp
  have hs2 (i : Fin m) : (1 - c i) * (p i * r i / c i) = δ / (1 - δ) * B i := by
    rw [hs i]
    simp only [c, A, B]
    by_cases hiS : i ∈ S
    · have hiU := hSU hiS
      by_cases hw : w ≤ M.reward i j
      · simp only [hiS, hiU, hw, and_self, if_true]; field_simp; ring
      · simp [hiS, hw]
    · simp [hiS]
  have hσ : ∑ i, A i = ∑ i ∈ U.filter (fun i => w ≤ M.reward i j), x.edge i j / M.onRate j := by
    simp only [A]
    rw [← Finset.sum_filter]
    congr 1; ext i; simp
  have ht : ∑ i, B i = ∑ i ∈ S.filter (fun i => w ≤ M.reward i j), x.edge i j / M.onRate j := by
    simp only [B]
    rw [← Finset.sum_filter]
    congr 1; ext i; simp
  have hsum1 : ∑ i, p i * r i / c i = ∑ i, A i + δ / (1 - δ) * ∑ i, B i := by
    simp_rw [hs]; rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hsum2 : ∑ i, (1 - c i) * (p i * r i / c i) = δ / (1 - δ) * ∑ i, B i := by
    simp_rw [hs2]; rw [← Finset.mul_sum]
  rw [hsum1, hsum2, hσ, ht] at H
  refine H.trans ?_
  unfold Market.expMinR
  apply integral_mono (expMin_integrable r p (fun i => (hp i).1) Finset.univ)
    (expMin_integrable _ _ (fun i => pOn_nonneg M hx i j) _)
  intro n
  apply min_le_min_left
  rw [Finset.sum_filter]
  apply Finset.sum_le_sum; intro i _
  simp only [p]
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd h1.2 h2
  · rw [zero_mul]; exact mul_nonneg (pOn_nonneg M hx i j) (Nat.cast_nonneg _)
  · simp

/-- Observations 3.1/3.3 restricted to a set `U` of offline types. -/
lemma restricted {m k : ℕ} (M : Market m k) {x : LPSol m k} (hx : M.onFeasible x) (j : Fin k)
    (U S : Finset (Fin m)) (hSU : S ⊆ U) {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 2)
    (hS : ∀ i ∈ S, M.pOn x i j ≤ 1 - δ) (hgap : ∑ i ∈ U \ S, x.edge i j ≤ (1 - δ) * M.onRate j) :
    ENNReal.ofReal ((1 - 1 / Real.exp 1 + δ ^ 4 / 200) * ∑ i ∈ U, M.reward i j * x.edge i j) ≤
      M.algJ x j := by
  let x' : LPSol m k := ⟨fun i l => if i ∈ U then x.edge i l else 0, x.abandon⟩
  have hγ := M.onRate_pos j
  have ha : 0 ≤ 1 - 1 / Real.exp 1 + δ ^ 4 / 200 := by
    have : 1 / Real.exp 1 ≤ 1 :=
      (div_le_one (Real.exp_pos 1)).mpr (Real.one_le_exp (by norm_num))
    have : 0 ≤ δ ^ 4 / 200 := by positivity
    linarith
  have hpp : ∀ i l, 0 ≤ M.pOn x i l ∧ M.pOn x i l ≤ 1 :=
    fun i l => ⟨pOn_nonneg M hx i l, pOn_le_one M hx i l⟩
  have hnn : ∀ i, 0 ≤ x.edge i j / M.onRate j := fun i => div_nonneg (hx.1.2.2.1 i j) hγ.le
  have H := stationary_reward_from_tails M x' (M.pOn x)
    (fun i => (x.abandon i / M.patience i).toNNReal) j
    (1 - 1 / Real.exp 1 + δ ^ 4 / 200) ha
    (fun i => by simp only [x']; split_ifs; exact hx.1.2.2.1 i j; exact le_rfl) hpp ?_
  · have e : M.lpGainSet x' {j} = ∑ i ∈ U, M.reward i j * x.edge i j := by
      simp only [Market.lpGainSet, Finset.sum_singleton, x', mul_ite, mul_zero]
      rw [← Finset.sum_filter]
      congr 1; ext i; simp
    rw [e] at H; exact H
  · intro w hw
    have hP := pointwise M hx j U S hSU hδ0 hδ hS w
    set σ := ∑ i ∈ U.filter (fun i => w ≤ M.reward i j), x.edge i j / M.onRate j with hσdef
    set t := ∑ i ∈ S.filter (fun i => w ≤ M.reward i j), x.edge i j / M.onRate j with htdef
    have hσx : (∑ i ∈ Finset.univ.filter (fun i => w ≤ M.reward i j), x'.edge i j) /
        M.onRate j = σ := by
      rw [hσdef, Finset.sum_div]
      simp only [x', ite_div, zero_div]
      rw [← Finset.sum_filter, Finset.filter_filter]
      congr 1; ext i; simp [and_comm]
    rw [hσx]
    have ht0 : 0 ≤ t := Finset.sum_nonneg fun i _ => hnn i
    have htσ : t ≤ σ := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset_filter _ hSU) (fun i _ _ => hnn i)
    have hσ1 : σ ≤ 1 := by
      calc σ ≤ ∑ i, x.edge i j / M.onRate j :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => hnn i)
        _ = (∑ i, x.edge i j) / M.onRate j := (Finset.sum_div ..).symm
        _ ≤ 1 := (div_le_one hγ).mpr (sum_le_rate M hx j _)
    have hgap' : σ - t ≤ 1 - δ := by
      have hsub : S.filter (fun i => w ≤ M.reward i j) ⊆ U.filter (fun i => w ≤ M.reward i j) :=
        Finset.filter_subset_filter _ hSU
      have hsplit := Finset.sum_sdiff hsub (f := fun i => x.edge i j / M.onRate j)
      have hle : ∑ i ∈ U.filter (fun i => w ≤ M.reward i j) \ S.filter (fun i => w ≤ M.reward i j),
          x.edge i j / M.onRate j ≤ ∑ i ∈ U \ S, x.edge i j / M.onRate j := by
        apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun i _ _ => hnn i)
        intro i hi
        simp only [Finset.mem_sdiff, Finset.mem_filter] at hi ⊢
        tauto
      have hUS : ∑ i ∈ U \ S, x.edge i j / M.onRate j ≤ 1 - δ := by
        rw [← Finset.sum_div, div_le_iff₀ hγ]; exact hgap
      rw [← hσdef, ← htdef] at hsplit
      linarith
    exact (case13 hδ0 hδ ht0 htσ hσ1 hgap').trans hP

lemma sample_meas (l : List ℝ) (F : Finset ℕ → ℝ) :
    Measurable fun u => F (pivotalSample l u) := by
  let endF (s : PSState) (u : ℕ → ℝ) := F (match s.pivot with
    | none => s.chosen
    | some (i,a) => if u l.length < a then insert i s.chosen else s.chosen)
  have finish (s) : Measurable (endF s) := by
    unfold endF
    cases hs : s.pivot with
    | none => simpa using (measurable_const (a := F s.chosen) :
        Measurable (fun _ : ℕ → ℝ => F s.chosen))
    | some z =>
      rcases z with ⟨i,a⟩
      simp only [apply_ite F]
      exact Measurable.ite (measurableSet_lt (measurable_pi_apply _) measurable_const)
        measurable_const measurable_const
  have branch (L : List (ℝ × ℕ)) (a b : PSState) (i : ℕ) (t : ℝ)
      (K : PSState → (ℕ → ℝ) → ℝ) (ha : Measurable (K a)) (hb : Measurable (K b)) :
      Measurable (fun u => K (if u i < t then a else b) u) := by
    have e : (fun u => K (if u i < t then a else b) u) =
        fun u => if u i < t then K a u else K b u := by funext u; split_ifs <;> rfl
    rw [e]
    exact Measurable.ite (measurableSet_lt (measurable_pi_apply _) measurable_const) ha hb
  have fold (L : List (ℝ × ℕ)) (s : PSState) : Measurable fun u : ℕ → ℝ =>
      endF (L.foldl (fun s vi => psStep s vi.2 vi.1 (u vi.2)) s) u := by
    induction L generalizing s with
    | nil => exact finish s
    | cons hd tl ih =>
      let K := fun (s : PSState) (u : ℕ → ℝ) =>
        endF (tl.foldl (fun s vi => psStep s vi.2 vi.1 (u vi.2)) s) u
      change Measurable fun u => K (psStep s hd.2 hd.1 (u hd.2)) u
      unfold psStep
      cases hs : s.pivot with
      | none => exact ih _
      | some z =>
        rcases z with ⟨i,a⟩
        by_cases hv : a+hd.1 ≤ 1 <;> simp only [hv,if_true,if_false] <;>
          exact branch tl _ _ _ _ K (ih _) (ih _)
  exact fold l.zipIdx ⟨none,∅⟩

lemma reward_meas {m k : ℕ} (M : Market m k) (p : Fin m → Fin k → ℝ)
    (j : Fin k) (q : Fin m → ℕ) : Measurable (M.proposalReward p j q) := by
  let L := M.proposalOrder j (countList q)
  let choose := fun S : Finset ℕ => if h : S.Nonempty then L[S.min' h]? else none
  let F := fun S : Finset ℕ => match choose S with
    | some a => M.reward a.2 j | none => 0
  exact sample_meas _ F

/-- Layer-cake bound: any family of tail weights dominated by `γ_j E[min(1,R_j(w))]` integrates
to at most `ALG_j`. -/
lemma tails_generic {m k : ℕ} (M : Market m k) {x : LPSol m k} (hx : M.onFeasible x) (j : Fin k)
    (T : Fin m → ℝ → ℝ≥0∞) (hTm : ∀ i, Measurable (T i))
    (hT : ∀ w : ℝ, 0 < w → ∑ i, T i w ≤ ENNReal.ofReal (M.onRate j) *
      ENNReal.ofReal (M.expMinR x j w)) :
    ∑ i, ∫⁻ w in Ioi 0, T i w ≤ M.algJ x j := by
  classical
  let p := M.pOn x
  have hp : ∀ i l, 0 ≤ p i l ∧ p i l ≤ 1 := fun i l => ⟨pOn_nonneg M hx i l, pOn_le_one M hx i l⟩
  let R : Fin m → ℝ≥0 := fun i => (x.abandon i / M.patience i).toNNReal
  let πq := fun q : Fin m → ℕ => ∏ i, (poissonMeasure (R i)).real {q i}
  let TT := fun q (w : ℝ) => uniformLaw {u | w ≤ M.proposalReward p j q u}
  have hTT (q) : Measurable (TT q) :=
    Antitone.measurable (fun _ _ hab => measure_mono fun _ hu => hab.trans hu)
  have hG (q) : M.proposalGain p j q = ∫⁻ w in Ioi 0, TT q w := by
    apply lintegral_eq_lintegral_meas_le
    · apply Filter.Eventually.of_forall; intro u
      unfold Market.proposalReward
      split <;> first | exact M.reward_nonneg _ _ | rfl
    · exact (reward_meas ..).aemeasurable
  let μ := Measure.pi fun i => poissonMeasure (R i)
  let F := fun (w : ℝ) (q : Fin m → ℕ) =>
    min 1 (∑ i ∈ Finset.univ.filter (fun i => w ≤ M.reward i j), p i j * (q i : ℝ))
  have tail (w : ℝ) (hw : 0 < w) : ∑' q, ENNReal.ofReal (πq q) * TT q w =
      ENNReal.ofReal (M.expMinR x j w) := by
    have hnn (q) : 0 ≤ F w q := le_min zero_le_one
      (Finset.sum_nonneg fun i _ => mul_nonneg (hp i j).1 (Nat.cast_nonneg _))
    have hi : Integrable (F w) μ := expMin_integrable R (fun i => p i j) (fun i => (hp i j).1) _
    have hm (q) : ENNReal.ofReal (πq q) = μ {q} := by
      simp [πq,μ,measureReal_def,← ENNReal.toReal_prod]
      exact ENNReal.prod_ne_top (fun i _ => measure_ne_top _ _)
    change _ = ENNReal.ofReal (∫ q, F w q ∂μ)
    rw [ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall hnn),
      lintegral_countable']
    apply tsum_congr; intro q
    rw [hm, show TT q w = _ from proposal_tail_fixed_state M p hp j q w hw]
    exact mul_comm ..
  calc
    _ = ∫⁻ w in Ioi 0, ∑ i, T i w := (lintegral_finsetSum _ (fun i _ => hTm i)).symm
    _ ≤ ∫⁻ w in Ioi 0, ENNReal.ofReal (M.onRate j) * ∑' q, ENNReal.ofReal (πq q) * TT q w :=
      lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioi).mono (fun w hw => by
        rw [tail w hw]; exact hT w hw))
    _ = _ := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_tsum]
      · simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← hG]
        rfl
      · intro q; exact (measurable_const.mul (hTT q)).aemeasurable

lemma ofReal_le_max (a : ℝ) : ENNReal.ofReal a = ENNReal.ofReal (max 0 a) := by
  rcases le_total a 0 with h | h
  · rw [max_eq_left h, ENNReal.ofReal_of_nonpos h, ENNReal.ofReal_zero]
  · rw [max_eq_right h]

/-- Observation 3.2 (Case 2). -/
lemma case2 {m k : ℕ} (M : Market m k) {x : LPSol m k} (hx : M.onFeasible x) (j : Fin k)
    {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 2)
    (h : ∀ w : ℝ, 0 ≤ w → M.lpGainBand x j w (w * (1 + ε)) < (1 - ε) * M.lpGainSet x {j}) :
    ENNReal.ofReal ((1 - 1 / Real.exp 1 + ε ^ 3 / 160) * M.lpGainSet x {j}) ≤ M.algJ x j := by
  have hγ := M.onRate_pos j
  let y : Fin m → ℝ := fun i => x.edge i j / M.onRate j
  let r : Fin m → ℝ := fun i => M.reward i j
  have hy : ∀ i, 0 ≤ y i := fun i => div_nonneg (hx.1.2.2.1 i j) hγ.le
  have hxe : ∀ i, 0 ≤ x.edge i j := fun i => hx.1.2.2.1 i j
  have hLP : M.lpGainSet x {j} = ∑ i, x.edge i j * r i := by
    simp only [Market.lpGainSet, Finset.sum_singleton, r]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hdiv (s : Finset (Fin m)) : ∑ i ∈ s, y i * r i = (∑ i ∈ s, x.edge i j * r i) / M.onRate j := by
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i _ => by simp only [y]; ring
  obtain ⟨ws, hws0, hmass, hgain⟩ := wstar y r hy (fun i => M.reward_nonneg i j) hε0 hε (by
    intro w hw
    have := h w hw
    rw [hdiv, hdiv]
    rw [← mul_div_assoc]
    apply div_lt_div_of_pos_right _ hγ
    unfold Market.lpGainBand at this
    rw [hLP] at this
    exact this)
  have hytot : ∑ i, y i ≤ 1 := by
    simp only [y]; rw [← Finset.sum_div]; exact (div_le_one hγ).mpr (sum_le_rate M hx j _)
  have hgain' : ε ^ 2 / 4 * ∑ i, x.edge i j * r i ≤ ∑ i, x.edge i j * max 0 (r i - ws) := by
    have e1 : ∑ i, y i * r i = (∑ i, x.edge i j * r i) / M.onRate j := hdiv _
    have e2 : ∑ i, y i * max 0 (r i - ws) = (∑ i, x.edge i j * max 0 (r i - ws)) / M.onRate j := by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i _ => by simp only [y]; ring
    rw [e1, e2, ← mul_div_assoc, div_le_div_iff_of_pos_right hγ] at hgain
    exact hgain
  have he1 : 1 / Real.exp 1 ≤ 1 :=
    (div_le_one (Real.exp_pos 1)).mpr (Real.one_le_exp (by norm_num))
  have hc1 : 0 ≤ 1 - 1 / Real.exp 1 := by linarith
  let f1 : Fin m → ℝ → ℝ≥0∞ := fun i =>
    (Iic (r i)).indicator (fun _ => ENNReal.ofReal ((1 - 1 / Real.exp 1) * x.edge i j))
  let f2 : Fin m → ℝ → ℝ≥0∞ := fun i =>
    (Ioc ws (r i)).indicator (fun _ => ENNReal.ofReal (ε / 40 * x.edge i j))
  have H := tails_generic M hx j (fun i w => f1 i w + f2 i w)
    (fun i => (measurable_const.indicator measurableSet_Iic).add
      (measurable_const.indicator measurableSet_Ioc)) (by
    intro w hw
    have hP := pointwise M hx j Finset.univ ∅ (Finset.empty_subset _) (by norm_num : (0:ℝ) < 1/2)
      le_rfl (by simp) w
    simp only [Finset.filter_empty, Finset.sum_empty, mul_zero, add_zero, one_mul] at hP
    set σ := ∑ i ∈ Finset.univ.filter (fun i => w ≤ M.reward i j), x.edge i j / M.onRate j
      with hσ
    have hσ0 : 0 ≤ σ := Finset.sum_nonneg fun i _ => hy i
    have hs1 : ∑ i, f1 i w = ENNReal.ofReal ((1 - 1 / Real.exp 1) * (M.onRate j * σ)) := by
      simp only [f1, indicator_apply, Set.mem_Iic, ← Finset.sum_filter]
      rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg hc1 (hxe i)), ← Finset.mul_sum,
        hσ, ← Finset.sum_div, mul_div_cancel₀ _ hγ.ne']
    have hs2 : ∑ i, f2 i w ≤ ENNReal.ofReal (ε / 40 * (M.onRate j * σ)) *
        (if ws < w then 1 else 0) := by
      simp only [f2, indicator_apply, Set.mem_Ioc, ← Finset.sum_filter]
      rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg (by positivity) (hxe i)),
        ← Finset.mul_sum]
      split_ifs with hw'
      · rw [mul_one]
        apply ENNReal.ofReal_le_ofReal
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [hσ, ← Finset.sum_div, mul_div_cancel₀ _ hγ.ne']
        apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun i _ _ => hxe i)
        intro i hi; simp only [Finset.mem_filter] at hi ⊢; exact ⟨hi.1, hi.2.2⟩
      · rw [mul_zero, Finset.filter_false_of_mem (fun i _ hi => hw' hi.1)]
        simp
    have hmain : (1 - 1 / Real.exp 1) * σ + (if ws < w then ε / 40 * σ else 0) ≤
        M.expMinR x j w := by
      refine le_trans ?_ hP
      split_ifs with hw'
      · have hσle : σ ≤ 1 - ε / 2 := by
          calc σ ≤ ∑ i ∈ Finset.univ.filter (fun i => ws < r i), y i := by
                apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun i _ _ => hy i)
                intro i hi; simp only [Finset.mem_filter, r] at hi ⊢
                exact ⟨hi.1, lt_of_lt_of_le hw' hi.2⟩
            _ ≤ (1 - ε / 2) * ∑ i, y i := hmass
            _ ≤ 1 - ε / 2 := by
                have : 0 ≤ 1 - ε / 2 := by linarith
                nlinarith
        have := L1 (d := ε / 2) (by linarith) (by linarith) hσ0 hσle
        have e : (1 - 1 / Real.exp 1 + ε / 2 / 20) * σ = (1 - 1 / Real.exp 1) * σ + ε / 40 * σ := by
          ring
        linarith
      · have hσle : σ ≤ 1 - 0 := by
          rw [sub_zero]
          calc σ ≤ ∑ i, y i :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => hy i)
            _ ≤ 1 := hytot
        have := L1 (d := 0) le_rfl (by norm_num) hσ0 hσle
        simp only [zero_div, add_zero] at this
        linarith
    rw [Finset.sum_add_distrib, hs1]
    refine (add_le_add le_rfl hs2).trans ?_
    rw [← ENNReal.ofReal_mul hγ.le]
    split_ifs with hw'
    · rw [mul_one, ← ENNReal.ofReal_add (by positivity) (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      rw [if_pos hw'] at hmain
      nlinarith
    · rw [mul_zero, add_zero]
      apply ENNReal.ofReal_le_ofReal
      rw [if_neg hw', add_zero] at hmain
      nlinarith)
  beta_reduce at H
  refine le_trans ?_ H
  have hI1 (i : Fin m) : ∫⁻ w in Ioi 0, f1 i w =
      ENNReal.ofReal ((1 - 1 / Real.exp 1) * x.edge i j * r i) := by
    simp only [f1]
    rw [setLIntegral_indicator measurableSet_Iic, Set.inter_comm, Set.Ioi_inter_Iic,
      setLIntegral_const, Real.volume_Ioc, sub_zero,
      ← ENNReal.ofReal_mul (mul_nonneg hc1 (hxe i))]
  have hI2 (i : Fin m) : ∫⁻ w in Ioi 0, f2 i w =
      ENNReal.ofReal (ε / 40 * x.edge i j * max 0 (r i - ws)) := by
    simp only [f2]
    have hsub : Ioc ws (r i) ∩ Ioi 0 = Ioc ws (r i) := by
      apply Set.inter_eq_left.mpr
      intro z hz; exact lt_of_le_of_lt hws0 hz.1
    rw [setLIntegral_indicator measurableSet_Ioc, hsub,
      setLIntegral_const, Real.volume_Ioc, ofReal_le_max (r i - ws),
      ← ENNReal.ofReal_mul (mul_nonneg (by positivity) (hxe i))]
  have hI (i : Fin m) : ∫⁻ w in Ioi 0, (f1 i w + f2 i w) =
      ENNReal.ofReal ((1 - 1 / Real.exp 1) * x.edge i j * r i) +
        ENNReal.ofReal (ε / 40 * x.edge i j * max 0 (r i - ws)) := by
    rw [lintegral_add_left (measurable_const.indicator measurableSet_Iic), hI1, hI2]
  have hA (i : Fin m) : 0 ≤ (1 - 1 / Real.exp 1) * x.edge i j * r i :=
    mul_nonneg (mul_nonneg hc1 (hxe i)) (M.reward_nonneg i j)
  have hB (i : Fin m) : 0 ≤ ε / 40 * x.edge i j * max 0 (r i - ws) :=
    mul_nonneg (mul_nonneg (by positivity) (hxe i)) (le_max_left _ _)
  rw [Finset.sum_congr rfl (fun i _ => (hI i).trans (ENNReal.ofReal_add (hA i) (hB i)).symm),
    ← ENNReal.ofReal_sum_of_nonneg (fun i _ => add_nonneg (hA i) (hB i))]
  apply ENNReal.ofReal_le_ofReal
  rw [Finset.sum_add_distrib, hLP]
  have e1 : ∑ i, (1 - 1 / Real.exp 1) * x.edge i j * r i =
      (1 - 1 / Real.exp 1) * ∑ i, x.edge i j * r i := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  have e2 : ∑ i, ε / 40 * x.edge i j * max 0 (r i - ws) =
      ε / 40 * ∑ i, x.edge i j * max 0 (r i - ws) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  rw [e1, e2]
  have : ε / 40 * (ε ^ 2 / 4 * ∑ i, x.edge i j * r i) ≤
      ε / 40 * ∑ i, x.edge i j * max 0 (r i - ws) :=
    mul_le_mul_of_nonneg_left hgain' (by positivity)
  nlinarith

/-- The boost function `b(ε) = ε⁴/200`. -/
lemma isBoost : IsBoost (fun ε : ℝ => ε ^ 4 / 200) := by
  refine ⟨by fun_prop, ?_, by norm_num⟩
  intro a ha b hb hab
  have := pow_lt_pow_left₀ hab (Set.mem_Ici.mp ha) (by norm_num : (4:ℕ) ≠ 0)
  simp only
  linarith

lemma lpj {m k : ℕ} (M : Market m k) (x : LPSol m k) (j : Fin k) :
    M.lpGainSet x {j} = ∑ i ∈ Finset.univ, M.reward i j * x.edge i j := by
  simp [Market.lpGainSet]

lemma isValidBoost : IsValidBoost (fun ε : ℝ => ε ^ 4 / 200) := by
  refine ⟨isBoost, ?_⟩
  intro ε hε0 hε1 m k M x hx j hcase
  have hx' := hx.1
  have hε2 : ε ≤ 1 / 2 := by linarith
  rcases hcase with h1 | h2 | ⟨S, hS1, hS2⟩
  · have := restricted M hx' j Finset.univ ∅ (Finset.empty_subset _) hε0 hε2 (by simp)
      (by simpa using h1)
    simp only at this ⊢
    rwa [lpj]
  · refine le_trans ?_ (case2 M hx' j hε0 hε2 h2)
    apply ENNReal.ofReal_le_ofReal
    apply mul_le_mul_of_nonneg_right _ (lp_nonneg M hx' j)
    have : ε ^ 4 ≤ ε ^ 3 := pow_le_pow_of_le_one hε0.le (by linarith) (by norm_num)
    have : 0 ≤ ε ^ 3 := by positivity
    linarith
  · have hgap : ∑ i ∈ Finset.univ \ S, x.edge i j ≤ (1 - ε) * M.onRate j := by
      have := Finset.sum_sdiff (Finset.subset_univ S) (f := fun i => x.edge i j)
      have := sum_le_rate M hx' j Finset.univ
      nlinarith
    have := restricted M hx' j Finset.univ S (Finset.subset_univ _) hε0 hε2 hS2 hgap
    simp only at this ⊢
    rwa [lpj]

/-- Stationary reward of Algorithm 1 dominates `Σ_j ALG_j` (via `proposal_dominance`). -/
lemma gain_ge {m k : ℕ} (M : Market m k) {x : LPSol m k} (hx : M.onFeasible x) :
    ((∑ j, M.algJ x j : ℝ≥0∞) : EReal) ≤ M.gain (M.alg1Policy x) := by
  have hpp : ∀ i l, 0 ≤ M.pOn x i l ∧ M.pOn x i l ≤ 1 :=
    fun i l => ⟨pOn_nonneg M hx i l, pOn_le_one M hx i l⟩
  have H := proposal_dominance M (M.pOn x) hpp
  have hR : ∀ i, M.offRate i / (M.patience i + ∑ l, M.onRate l * M.pOn x i l) =
      x.abandon i / M.patience i := by
    intro i
    have ha := abandon_pos M hx i
    have hμ := M.patience_pos i
    have hsum : ∑ l, M.onRate l * M.pOn x i l = M.patience i / x.abandon i * ∑ l, x.edge i l := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      have := M.onRate_pos l
      unfold Market.pOn
      field_simp
    rw [hsum, ← hx.1.1 i]
    have hpos : 0 ≤ ∑ l, x.edge i l := Finset.sum_nonneg fun l _ => hx.1.2.2.1 i l
    field_simp
  simp only at H
  simp_rw [hR] at H
  exact H

end OBS

theorem solution : ∃ b : ℝ → ℝ, IsValidBoost b ∧ ∀ ε ε' : ℝ, 0 < ε → ε < 1 / 10 → 0 < ε' →
    b ε' = 2 * ε → ∃ c : ℝ, 0 < c ∧
      ∀ (m k : ℕ) (M : Market m k) (x : LPSol m k), M.IsTLPonOptimal x →
        M.lpGainSet x (Finset.univ \ M.hardSet x ε ε') ≥ ε * M.lpGainSet x Finset.univ →
        M.gain (M.alg1Policy x) ≥
          (((1 - 1 / Real.exp 1 + c) * M.lpGainSet x Finset.univ : ℝ) : EReal) := by
  refine ⟨fun ε => ε ^ 4 / 200, OBS.isValidBoost, ?_⟩
  intro ε ε' hε0 hε1 hε'0 hb
  simp only at hb
  refine ⟨ε ^ 4 / 200 * ε, by positivity, ?_⟩
  intro m k M x hx hJ
  have hx' := hx.1
  set β := ε ^ 4 / 200 with hβ
  have hβ0 : 0 ≤ β := by positivity
  have hβ1 : β ≤ ε := by
    have : ε ^ 4 ≤ ε := pow_le_of_le_one hε0.le (by linarith) (by norm_num)
    rw [hβ]; linarith
  have hε2 : ε ≤ 1 / 2 := by linarith
  have he1 : 1 / Real.exp 1 ≤ 1 :=
    (div_le_one (Real.exp_pos 1)).mpr (Real.one_le_exp (by norm_num))
  have he2 : 0 < 1 / Real.exp 1 := by positivity
  let H := M.hardSet x ε ε'
  let coef : Fin k → ℝ := fun j => 1 - 1 / Real.exp 1 + if j ∈ H then 0 else β
  have hj : ∀ j, ENNReal.ofReal (coef j * M.lpGainSet x {j}) ≤ M.algJ x j := by
    intro j
    simp only [coef]
    split_ifs with hjH
    · rw [add_zero]; exact online_type_gain_bound M x hx j
    · have hnh : ¬ M.IsHard x ε ε' j := by
        intro hh; exact hjH (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hh⟩)
      by_cases hband : ∃ rj : ℝ, 0 ≤ rj ∧
          M.lpGainBand x j rj (rj * (1 + ε)) ≥ (1 - ε) * M.lpGainSet x {j}
      · obtain ⟨rj, hrj0, hrj⟩ := hband
        let U := Finset.univ.filter (fun i => rj ≤ M.reward i j ∧ M.reward i j ≤ rj * (1 + ε))
        let S := U.filter (fun i => M.pOn x i j < 1 - ε')
        have hii : ∑ i ∈ Finset.univ.filter (fun i => rj ≤ M.reward i j ∧
            M.reward i j ≤ rj * (1 + ε) ∧ 1 - ε' ≤ M.pOn x i j), x.edge i j / M.onRate j <
            1 - 2 * ε' := by
          by_contra hc; push_neg at hc; exact hnh ⟨rj, hrj0, hrj, hc⟩
        have hγ := M.onRate_pos j
        have hnn0 : 0 ≤ ∑ i ∈ Finset.univ.filter (fun i => rj ≤ M.reward i j ∧
            M.reward i j ≤ rj * (1 + ε) ∧ 1 - ε' ≤ M.pOn x i j), x.edge i j / M.onRate j :=
          Finset.sum_nonneg fun i _ => div_nonneg (hx'.1.2.2.1 i j) hγ.le
        have hε'2 : ε' ≤ 1 / 2 := by linarith
        have hUS : U \ S = Finset.univ.filter (fun i => rj ≤ M.reward i j ∧
            M.reward i j ≤ rj * (1 + ε) ∧ 1 - ε' ≤ M.pOn x i j) := by
          ext i; simp only [U, S, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, h2, not_lt.mp fun h => h3 ⟨⟨h1, h2⟩, h⟩⟩
          · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h2⟩, fun h => absurd h.2 (not_lt.mpr h3)⟩
        have hgap : ∑ i ∈ U \ S, x.edge i j ≤ (1 - ε') * M.onRate j := by
          rw [hUS]
          have : (∑ i ∈ Finset.univ.filter (fun i => rj ≤ M.reward i j ∧
              M.reward i j ≤ rj * (1 + ε) ∧ 1 - ε' ≤ M.pOn x i j), x.edge i j) / M.onRate j ≤
              1 - ε' := by rw [Finset.sum_div]; linarith
          rwa [div_le_iff₀ hγ] at this
        have hR := OBS.restricted M hx' j U S (Finset.filter_subset _ _) hε'0 hε'2
          (fun i hi => (Finset.mem_filter.mp hi).2.le) hgap
        rw [hb] at hR
        refine le_trans ?_ hR
        apply ENNReal.ofReal_le_ofReal
        have hband' : (1 - ε) * M.lpGainSet x {j} ≤ ∑ i ∈ U, M.reward i j * x.edge i j := by
          refine hrj.trans (le_of_eq ?_)
          unfold Market.lpGainBand
          exact Finset.sum_congr rfl fun i _ => mul_comm _ _
        have hLP := OBS.lp_nonneg M hx' j
        have hc0 : 0 ≤ 1 - 1 / Real.exp 1 + 2 * ε := by linarith
        calc (1 - 1 / Real.exp 1 + β) * M.lpGainSet x {j}
            ≤ (1 - 1 / Real.exp 1 + 2 * ε) * ((1 - ε) * M.lpGainSet x {j}) := by
              have : 1 - 1 / Real.exp 1 + β ≤ (1 - 1 / Real.exp 1 + 2 * ε) * (1 - ε) := by
                have h1 : 2 * ε ^ 2 ≤ ε / 5 := by nlinarith
                have h2 : 0 ≤ 1 / Real.exp 1 * ε := by positivity
                have h3 : β ≤ ε / 2 := by
                  have : ε ^ 4 ≤ ε := pow_le_of_le_one hε0.le (by linarith) (by norm_num)
                  rw [hβ]; linarith
                have e : (1 - 1 / Real.exp 1 + 2 * ε) * (1 - ε) =
                    1 - 1 / Real.exp 1 + ε + 1 / Real.exp 1 * ε - 2 * ε ^ 2 := by ring
                rw [e]; linarith
              nlinarith
          _ ≤ _ := mul_le_mul_of_nonneg_left hband' hc0
      · push_neg at hband
        refine le_trans ?_ (OBS.case2 M hx' j hε0 hε2 hband)
        apply ENNReal.ofReal_le_ofReal
        apply mul_le_mul_of_nonneg_right _ (OBS.lp_nonneg M hx' j)
        have : ε ^ 4 ≤ ε ^ 3 := pow_le_pow_of_le_one hε0.le (by linarith) (by norm_num)
        have : 0 ≤ ε ^ 3 := by positivity
        rw [hβ]; linarith
  have hsum : ENNReal.ofReal (∑ j, coef j * M.lpGainSet x {j}) ≤ ∑ j, M.algJ x j := by
    have hnn : ∀ j, 0 ≤ coef j * M.lpGainSet x {j} := fun j =>
      mul_nonneg (by simp only [coef]; split_ifs <;> linarith) (OBS.lp_nonneg M hx' j)
    rw [ENNReal.ofReal_sum_of_nonneg (fun j _ => hnn j)]
    exact Finset.sum_le_sum fun j _ => hj j
  have hval : (1 - 1 / Real.exp 1 + β * ε) * M.lpGainSet x Finset.univ ≤
      ∑ j, coef j * M.lpGainSet x {j} := by
    have hsplit : ∑ j, coef j * M.lpGainSet x {j} =
        (1 - 1 / Real.exp 1) * M.lpGainSet x Finset.univ +
          β * M.lpGainSet x (Finset.univ \ H) := by
      simp only [coef, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul]
      congr 1
      · rw [← Finset.mul_sum]; simp [Market.lpGainSet]
      · rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, ← Finset.mul_sum]
        congr 1
        simp only [Market.lpGainSet, Finset.sum_singleton]
        apply Finset.sum_congr _ (fun _ _ => rfl)
        ext j; simp
    rw [hsplit]
    have : β * (ε * M.lpGainSet x Finset.univ) ≤ β * M.lpGainSet x (Finset.univ \ H) :=
      mul_le_mul_of_nonneg_left hJ hβ0
    nlinarith
  calc (((1 - 1 / Real.exp 1 + β * ε) * M.lpGainSet x Finset.univ : ℝ) : EReal)
      ≤ ((ENNReal.ofReal ((1 - 1 / Real.exp 1 + β * ε) * M.lpGainSet x Finset.univ) : ℝ≥0∞) :
          EReal) := by
        rw [EReal.coe_ennreal_ofReal]; exact_mod_cast le_max_left _ _
    _ ≤ ((∑ j, M.algJ x j : ℝ≥0∞) : EReal) :=
        EReal.coe_ennreal_le_coe_ennreal_iff.mpr ((ENNReal.ofReal_le_ofReal hval).trans hsum)
    _ ≤ M.gain (M.alg1Policy x) := OBS.gain_ge M hx'
