-- Prove2me | solution 1 for BramsonQueueing.FIFOKelly.FluidLimit.fifo_associated
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T23:50:08.919788+00:00
-- url     : https://prove2.me/submissions/b560595f-3d66-4b8b-8e45-6a8f67c4fd42

import Mathlib
import Definitions.hex_72.hex_d7.Def_BramsonQueueing_FIFOKelly_QNEq

namespace BQ4_FL

open Filter Set Topology

theorem aa_lemma {E : Type} [NormedAddCommGroup E] [ProperSpace E] (B : ℝ)
    (f : ℕ → ℝ → E)
    (hL : ∀ n t s, 0 ≤ t → 0 ≤ s → ‖f n t - f n s‖ ≤ |t - s|)
    (h0 : ∀ n, ‖f n 0‖ ≤ B) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ g : ℝ → E,
      (∀ t s, 0 ≤ t → 0 ≤ s → ‖g t - g s‖ ≤ |t - s|) ∧
      ∀ R, 0 ≤ R → ∀ ε, 0 < ε → ∀ᶠ n in atTop, ∀ t ∈ Icc (0:ℝ) R, ‖f (φ n) t - g t‖ < ε := by

  let F : ℕ → (ℚ → E) := fun n q => f n |(q:ℝ)|
  have hbd : ∀ n (q : ℚ), ‖F n q‖ ≤ B + |(q:ℝ)| := by
    intro n q
    have h1 := hL n |(q:ℝ)| 0 (abs_nonneg _) le_rfl
    have h2 := h0 n
    have : ‖f n |(q:ℝ)|‖ ≤ ‖f n |(q:ℝ)| - f n 0‖ + ‖f n 0‖ := by
      have := norm_add_le (f n |(q:ℝ)| - f n 0) (f n 0)
      simpa using this
    simp only [F]
    rw [sub_zero, abs_abs] at h1
    linarith
  have hK : IsCompact (Set.pi univ (fun q : ℚ => Metric.closedBall (0:E) (B + |(q:ℝ)|))) :=
    isCompact_univ_pi (fun q => isCompact_closedBall _ _)
  have hmem : ∀ n, F n ∈ Set.pi univ (fun q : ℚ => Metric.closedBall (0:E) (B + |(q:ℝ)|)) := by
    intro n q _
    simpa [Metric.mem_closedBall, dist_zero_right] using hbd n q
  obtain ⟨G, -, φ, hφ, hconv⟩ := hK.tendsto_subseq hmem
  have hq : ∀ q : ℚ, Tendsto (fun n => f (φ n) |(q:ℝ)|) atTop (𝓝 (G q)) := by
    intro q
    have := ((continuous_apply q).tendsto G).comp hconv
    exact this

  have hUC : ∀ R, 0 ≤ R → ∀ ε, 0 < ε → ∃ N, ∀ n ≥ N, ∀ m ≥ N, ∀ t ∈ Icc (0:ℝ) R,
      ‖f (φ n) t - f (φ m) t‖ < ε := by
    intro R hR ε hε
    obtain ⟨M, hM⟩ := exists_nat_gt (4 / ε)
    have hMpos : (0:ℝ) < M := lt_trans (by positivity) hM
    have hM1 : 1 / (M:ℝ) < ε / 4 := by
      rw [div_lt_div_iff₀ hMpos (by norm_num)]
      have := (div_lt_iff₀ hε).1 hM
      linarith
    have hev : ∀ᶠ n in atTop, ∀ i ∈ Finset.range (⌊R * M⌋₊ + 1),
        ‖f (φ n) |(((i:ℚ) / M : ℚ) : ℝ)| - G ((i:ℚ) / M)‖ < ε / 4 := by
      rw [eventually_all_finset]
      intro i _
      have := (hq ((i:ℚ) / M))
      exact (tendsto_iff_norm_sub_tendsto_zero.1 this).eventually (gt_mem_nhds (by positivity))
    obtain ⟨N, hN⟩ := eventually_atTop.1 hev
    refine ⟨N, fun n hn m hm t ht => ?_⟩
    set i := ⌊t * M⌋₊ with hi
    have ht0 : 0 ≤ t := ht.1
    have hi_mem : i ∈ Finset.range (⌊R * M⌋₊ + 1) := by
      rw [Finset.mem_range, Nat.lt_succ_iff]
      exact Nat.floor_le_floor (mul_le_mul_of_nonneg_right ht.2 hMpos.le)
    have hqv : ((((i:ℚ) / M : ℚ)) : ℝ) = (i:ℝ) / M := by push_cast; ring
    have hq0 : (0:ℝ) ≤ (i:ℝ) / M := by positivity
    have hqt : |t - (i:ℝ) / M| < ε / 4 := by
      have h1 : (i:ℝ) ≤ t * M := Nat.floor_le (by positivity)
      have h2 : t * M < i + 1 := Nat.lt_floor_add_one _
      have h1' : (i:ℝ) / M ≤ t := by rw [div_le_iff₀ hMpos]; exact h1
      have h2' : t < (i:ℝ) / M + 1 / M := by
        rw [← add_div, lt_div_iff₀ hMpos]; exact h2
      rw [abs_lt]; constructor <;> linarith
    have e1 := hN n hn i hi_mem
    have e2 := hN m hm i hi_mem
    rw [hqv, abs_of_nonneg hq0] at e1 e2
    have l1 := hL (φ n) t ((i:ℝ) / M) ht0 hq0
    have l2 := hL (φ m) t ((i:ℝ) / M) ht0 hq0
    have : ‖f (φ n) t - f (φ m) t‖ ≤ ‖f (φ n) t - f (φ n) ((i:ℝ) / M)‖ +
        ‖f (φ n) ((i:ℝ) / M) - G ((i:ℚ) / M)‖ + ‖f (φ m) ((i:ℝ) / M) - G ((i:ℚ) / M)‖ +
        ‖f (φ m) t - f (φ m) ((i:ℝ) / M)‖ := by
      have h1 := norm_sub_le_norm_sub_add_norm_sub (f (φ n) t) (f (φ n) ((i:ℝ) / M)) (f (φ m) t)
      have h2 := norm_sub_le_norm_sub_add_norm_sub (f (φ n) ((i:ℝ) / M)) (G ((i:ℚ) / M))
        (f (φ m) t)
      have h3 := norm_sub_le_norm_sub_add_norm_sub (G ((i:ℚ) / M)) (f (φ m) ((i:ℝ) / M))
        (f (φ m) t)
      have r1 : ‖G ((i:ℚ) / M) - f (φ m) ((i:ℝ) / M)‖ = ‖f (φ m) ((i:ℝ) / M) - G ((i:ℚ) / M)‖ :=
        norm_sub_rev _ _
      have r2 : ‖f (φ m) ((i:ℝ) / M) - f (φ m) t‖ = ‖f (φ m) t - f (φ m) ((i:ℝ) / M)‖ :=
        norm_sub_rev _ _
      linarith
    linarith
  have hCauchy : ∀ t, 0 ≤ t → CauchySeq (fun n => f (φ n) t) := by
    intro t ht
    rw [Metric.cauchySeq_iff']
    intro ε hε
    obtain ⟨N, hN⟩ := hUC t ht ε hε
    exact ⟨N, fun n hn => by rw [dist_eq_norm]; exact hN n hn N le_rfl t ⟨ht, le_rfl⟩⟩
  let g : ℝ → E := fun t => limUnder atTop (fun n => f (φ n) t)
  have hg : ∀ t, 0 ≤ t → Tendsto (fun n => f (φ n) t) atTop (𝓝 (g t)) :=
    fun t ht => (hCauchy t ht).tendsto_limUnder
  refine ⟨φ, hφ, g, ?_, ?_⟩
  · intro t s ht hs
    have := ((hg t ht).sub (hg s hs)).norm
    exact le_of_tendsto' this (fun n => hL (φ n) t s ht hs)
  · intro R hR ε hε
    obtain ⟨N, hN⟩ := hUC R hR (ε / 2) (by linarith)
    rw [eventually_atTop]
    refine ⟨N, fun n hn t ht => ?_⟩
    have hlim := ((tendsto_const_nhds (x := f (φ n) t)).sub (hg t ht.1)).norm
    have : ‖f (φ n) t - g t‖ ≤ ε / 2 := by
      refine le_of_tendsto hlim ?_
      rw [eventually_atTop]
      exact ⟨N, fun m hm => (hN n hn m hm t ht).le⟩
    linarith

end BQ4_FL

namespace BQ4_FL

open Filter Set Topology

def UC (f : ℕ → ℝ → ℝ) (g : ℝ → ℝ) : Prop :=
  ∀ R, 0 ≤ R → ∀ ε, 0 < ε → ∀ᶠ n in atTop, ∀ t ∈ Icc (0:ℝ) R, |f n t - g t| < ε

def UCl (f g : ℕ → ℝ → ℝ) : Prop :=
  ∀ R, 0 ≤ R → ∀ ε, 0 < ε → ∀ᶠ n in atTop, ∀ t ∈ Icc (0:ℝ) R, |f n t - g n t| < ε

theorem UC.add {f₁ f₂ : ℕ → ℝ → ℝ} {g₁ g₂ : ℝ → ℝ} (h₁ : UC f₁ g₁) (h₂ : UC f₂ g₂) :
    UC (fun n t => f₁ n t + f₂ n t) (fun t => g₁ t + g₂ t) := by
  intro R hR ε hε
  filter_upwards [h₁ R hR (ε/2) (by linarith), h₂ R hR (ε/2) (by linarith)] with n h1 h2 t ht
  have a := h1 t ht; have b := h2 t ht
  rw [abs_lt] at a b ⊢; constructor <;> linarith

theorem UC.sub {f₁ f₂ : ℕ → ℝ → ℝ} {g₁ g₂ : ℝ → ℝ} (h₁ : UC f₁ g₁) (h₂ : UC f₂ g₂) :
    UC (fun n t => f₁ n t - f₂ n t) (fun t => g₁ t - g₂ t) := by
  intro R hR ε hε
  filter_upwards [h₁ R hR (ε/2) (by linarith), h₂ R hR (ε/2) (by linarith)] with n h1 h2 t ht
  have a := h1 t ht; have b := h2 t ht
  rw [abs_lt] at a b ⊢; constructor <;> linarith

theorem UC.const_mul {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ} (c : ℝ) (h : UC f g) :
    UC (fun n t => c * f n t) (fun t => c * g t) := by
  intro R hR ε hε
  filter_upwards [h R hR (ε / (|c| + 1)) (by positivity)] with n h1 t ht
  have a := h1 t ht
  rw [← mul_sub, abs_mul]
  have hc : 0 ≤ |c| := abs_nonneg c
  calc |c| * |f n t - g t| ≤ |c| * (ε / (|c| + 1)) := by gcongr
    _ < ε := by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith

theorem UC.of_eq {g : ℝ → ℝ} : UC (fun _ t => g t) g := by
  intro R hR ε hε
  exact Eventually.of_forall fun n t _ => by simpa using hε

theorem UC.congr {f f' : ℕ → ℝ → ℝ} {g g' : ℝ → ℝ} (h : UC f g)
    (hf : ∀ n t, 0 ≤ t → f n t = f' n t) (hg : ∀ t, 0 ≤ t → g t = g' t) : UC f' g' := by
  intro R hR ε hε
  filter_upwards [h R hR ε hε] with n h1 t ht
  rw [← hf n t ht.1, ← hg t ht.1]; exact h1 t ht

theorem UC.of_UCl {f f' : ℕ → ℝ → ℝ} {g : ℝ → ℝ} (h : UC f' g) (h' : UCl f f') : UC f g := by
  intro R hR ε hε
  filter_upwards [h R hR (ε/2) (by linarith), h' R hR (ε/2) (by linarith)] with n h1 h2 t ht
  have a := h1 t ht; have b := h2 t ht
  rw [abs_lt] at a b ⊢; constructor <;> linarith

theorem UC.sum {ι : Type} (s : Finset ι) {f : ι → ℕ → ℝ → ℝ} {g : ι → ℝ → ℝ}
    (h : ∀ i ∈ s, UC (f i) (g i)) :
    UC (fun n t => ∑ i ∈ s, f i n t) (fun t => ∑ i ∈ s, g i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (UC.of_eq (g := fun _ => (0:ℝ)))
  | insert a s ha ih =>
    have h1 := h a (Finset.mem_insert_self a s)
    have h2 := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    have := h1.add h2
    refine this.congr ?_ ?_
    · intro n t _; rw [Finset.sum_insert ha]
    · intro t _; rw [Finset.sum_insert ha]

theorem UC.ite (c : Prop) [Decidable c] {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ} (h : UC f g) :
    UC (fun n t => if c then f n t else 0) (fun t => if c then g t else 0) := by
  by_cases hc : c
  · simpa [hc] using h
  · simpa [hc] using (UC.of_eq (g := fun _ => (0:ℝ)))

theorem UC.tendsto {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ} (h : UC f g) (t : ℝ) (ht : 0 ≤ t) :
    Tendsto (fun n => f n t) atTop (𝓝 (g t)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h t ht ε hε)
  exact ⟨N, fun n hn => by rw [Real.dist_eq]; exact hN n hn t ⟨ht, le_rfl⟩⟩

theorem UC.unique {f : ℕ → ℝ → ℝ} {g g' : ℝ → ℝ} (h : UC f g) (h' : UC f g') (t : ℝ)
    (ht : 0 ≤ t) : g t = g' t :=
  tendsto_nhds_unique (h.tendsto t ht) (h'.tendsto t ht)

theorem lin_bound {s : ℕ → ℝ} {μ : ℝ} (h : Tendsto (fun n : ℕ => s n / n) atTop (𝓝 μ)) :
    ∀ ε, 0 < ε → ∃ C, 0 ≤ C ∧ ∀ n : ℕ, |s n - μ * n| ≤ ε * n + C := by
  intro ε hε
  have hev : ∀ᶠ n : ℕ in atTop, |s n / n - μ| < ε := by
    have := (tendsto_iff_norm_sub_tendsto_zero.1 h).eventually (gt_mem_nhds hε)
    simpa [Real.norm_eq_abs] using this
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  refine ⟨∑ i ∈ Finset.range (N + 1), |s i - μ * i|, Finset.sum_nonneg (fun _ _ => abs_nonneg _),
    fun n => ?_⟩
  by_cases hn : n ≤ N
  · have := Finset.single_le_sum (f := fun i => |s i - μ * i|) (fun _ _ => abs_nonneg _)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hn))
    have : 0 ≤ ε * n := by positivity
    linarith
  · push Not at hn
    have hnpos : (0:ℝ) < n := by exact_mod_cast (lt_of_le_of_lt (Nat.zero_le N) hn)
    have h1 := hN n hn.le
    have : s n - μ * n = n * (s n / n - μ) := by field_simp
    rw [this, abs_mul, abs_of_pos hnpos]
    have : (0:ℝ) ≤ ∑ i ∈ Finset.range (N + 1), |s i - μ * i| :=
      Finset.sum_nonneg (fun _ _ => abs_nonneg _)
    nlinarith

theorem inv1 {m ε C T : ℝ} (hm : 0 < m) (hε : 0 < ε) (hεm : ε ≤ m / 2) (F : ℕ → ℝ)
    (hF : ∀ N : ℕ, |F N - m * N| ≤ ε * N + C) (D : ℕ) (h1 : F D ≤ T) (h2 : T < F (D + 1)) :
    |m * D - T| ≤ ε * D + ε + C + m ∧ m * D ≤ 2 * (T + C) := by
  have a := hF D
  have b := hF (D + 1)
  push_cast at b
  rw [abs_le] at a b
  have hD : (0:ℝ) ≤ D := Nat.cast_nonneg D
  constructor
  · rw [abs_le]; constructor <;> nlinarith
  · nlinarith

theorem tendsto_div_atTop_const {a : ℕ → ℝ} (hat : Tendsto a atTop atTop) (α : ℝ) :
    Tendsto (fun n => α / a n) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop hat

theorem inv_asymp {m : ℝ} (hm : 0 < m) (a : ℕ → ℝ) (ha : ∀ n, 0 < a n)
    (hat : Tendsto a atTop atTop) (c : ℕ → ℝ) (hc0 : ∀ n, 0 ≤ c n)
    (hc : Tendsto (fun n => c n / a n) atTop (𝓝 0)) (F : ℕ → ℕ → ℝ)
    (hF : ∀ ε, 0 < ε → ∃ C, 0 ≤ C ∧ ∀ n N, |F n N - m * N| ≤ ε * N + C + c n)
    (D : ℕ → ℝ → ℕ) (T : ℕ → ℝ → ℝ)
    (hDT : ∀ n t, 0 ≤ t → F n (D n t) ≤ T n t ∧ T n t < F n (D n t + 1) ∧ 0 ≤ T n t ∧
      T n t ≤ a n * t) :
    UCl (fun n t => (D n t : ℝ) / a n) (fun n t => T n t / (m * a n)) := by
  intro R hR η hη
  set ε := min (m / 2) (η * m ^ 2 / (4 * (R + 1))) with hεdef
  have hε : 0 < ε := lt_min (by linarith) (by positivity)
  have hεm : ε ≤ m / 2 := min_le_left _ _
  have hεη : ε ≤ η * m ^ 2 / (4 * (R + 1)) := min_le_right _ _
  obtain ⟨C, hC0, hC⟩ := hF ε hε

  have hQ : Tendsto (fun n => ((2 * ε * C / m + ε + C + m) / m) / a n +
      ((2 * ε / m + 1) / m) * (c n / a n)) atTop (𝓝 0) := by
    have := (tendsto_div_atTop_const hat ((2 * ε * C / m + ε + C + m) / m)).add
      (hc.const_mul ((2 * ε / m + 1) / m))
    simpa using this
  filter_upwards [hQ.eventually (gt_mem_nhds (by linarith : (0:ℝ) < η / 2))] with n hn t ht
  obtain ⟨h1, h2, h3, h4⟩ := hDT n t ht.1
  have han := ha n
  have hF' : ∀ N : ℕ, |F n N - m * N| ≤ ε * N + (C + c n) := fun N => by
    have := hC n N; linarith
  obtain ⟨i1, i2⟩ := inv1 hm hε hεm (F n) hF' (D n t) h1 h2
  have hTR : T n t ≤ a n * R := le_trans h4 (mul_le_mul_of_nonneg_left ht.2 han.le)
  set d : ℝ := (D n t : ℝ)
  have hd0 : 0 ≤ d := Nat.cast_nonneg _
  have key : |m * d - T n t| ≤ 2 * ε * (a n * R) / m +
      (2 * ε * (C + c n) / m + ε + C + c n + m) := by
    have : ε * d ≤ 2 * ε * (a n * R + C + c n) / m := by
      rw [le_div_iff₀ hm]
      nlinarith
    have e : 2 * ε * (a n * R + C + c n) / m = 2 * ε * (a n * R) / m + 2 * ε * (C + c n) / m := by
      ring
    linarith
  have expr : d / a n - T n t / (m * a n) = (m * d - T n t) / (m * a n) := by
    field_simp
  rw [expr, abs_div, abs_of_pos (by positivity : 0 < m * a n), div_lt_iff₀ (by positivity)]
  have hR1 : 2 * ε * R / m ^ 2 < η / 2 := by
    rw [div_lt_iff₀ (by positivity)]
    have : ε * (4 * (R + 1)) ≤ η * m ^ 2 := by
      rw [le_div_iff₀ (by positivity)] at hεη; linarith
    nlinarith
  have hn' : (2 * ε * (C + c n) / m + ε + C + c n + m) / (m * a n) < η / 2 := by
    have e : (2 * ε * (C + c n) / m + ε + C + c n + m) / (m * a n) =
        ((2 * ε * C / m + ε + C + m) / m) / a n + ((2 * ε / m + 1) / m) * (c n / a n) := by
      field_simp; ring
    rw [e]; exact hn
  have e1 : 2 * ε * (a n * R) / m = (2 * ε * R / m ^ 2) * (m * a n) := by
    field_simp
  have e2 : (2 * ε * (C + c n) / m + ε + C + c n + m) =
      ((2 * ε * (C + c n) / m + ε + C + c n + m) / (m * a n)) * (m * a n) := by
    field_simp
  have hma : 0 < m * a n := by positivity
  calc |m * d - T n t| ≤ _ := key
    _ = (2 * ε * R / m ^ 2) * (m * a n) +
        ((2 * ε * (C + c n) / m + ε + C + c n + m) / (m * a n)) * (m * a n) := by
        rw [← e1, ← e2]
    _ < (η / 2) * (m * a n) + (η / 2) * (m * a n) := by
        gcongr
    _ = η * (m * a n) := by ring

theorem lin_scaled {m : ℝ} (a : ℕ → ℝ) (ha : ∀ n, 0 < a n)
    (hat : Tendsto a atTop atTop) (c : ℕ → ℝ) (hc0 : ∀ n, 0 ≤ c n)
    (hc : Tendsto (fun n => c n / a n) atTop (𝓝 0)) (F : ℕ → ℕ → ℝ)
    (hF : ∀ ε, 0 < ε → ∃ C, 0 ≤ C ∧ ∀ n N, |F n N - m * N| ≤ ε * N + C + c n)
    (Nf : ℕ → ℝ → ℕ)
    (hN : ∀ R, 0 ≤ R → ∃ M, ∀ᶠ n in atTop, ∀ t ∈ Icc (0:ℝ) R, (Nf n t : ℝ) ≤ M * a n) :
    UCl (fun n t => F n (Nf n t) / a n) (fun n t => m * Nf n t / a n) := by
  intro R hR η hη
  obtain ⟨M, hM⟩ := hN R hR
  set ε := η / (2 * (|M| + 1)) with hεdef
  have hε : 0 < ε := by positivity
  obtain ⟨C, hC0, hC⟩ := hF ε hε
  have hQ : Tendsto (fun n => C / a n + c n / a n) atTop (𝓝 0) := by
    simpa using (tendsto_div_atTop_const hat C).add hc
  filter_upwards [hM, hQ.eventually (gt_mem_nhds (by linarith : (0:ℝ) < η / 2))]
    with n hMn hn t ht
  have han := ha n
  have h1 := hC n (Nf n t)
  have h2 := hMn t ht
  have e : F n (Nf n t) / a n - m * Nf n t / a n = (F n (Nf n t) - m * Nf n t) / a n := by ring
  rw [e, abs_div, abs_of_pos han, div_lt_iff₀ han]
  have hMa : (Nf n t : ℝ) ≤ |M| * a n := le_trans h2 (by gcongr; exact le_abs_self M)
  have h3 : ε * (Nf n t : ℝ) ≤ ε * (|M| * a n) := by gcongr
  have h4 : ε * (|M| * a n) < η / 2 * a n := by
    rw [hεdef]
    have : η / (2 * (|M| + 1)) * (|M| * a n) = (η / 2) * a n * (|M| / (|M| + 1)) := by
      field_simp
    rw [this]
    have : |M| / (|M| + 1) < 1 := by rw [div_lt_one (by positivity)]; linarith
    have hpos : 0 < η / 2 * a n := by positivity
    nlinarith
  have h5 : C + c n < η / 2 * a n := by
    have : C / a n + c n / a n = (C + c n) / a n := by ring
    rw [this, div_lt_iff₀ han] at hn; linarith
  linarith

end BQ4_FL

namespace BQ4_FL

open BramsonQueueing.FIFOKelly
open Filter Set Topology MeasureTheory

theorem nat_eq_of_abs_lt {a b : ℕ} (h : |(a:ℝ) - b| < 1) : a = b := by
  rcases lt_trichotomy a b with hab | hab | hab
  · have : (a:ℝ) + 1 ≤ b := by exact_mod_cast hab
    rw [abs_lt] at h; linarith
  · exact hab
  · have : (b:ℝ) + 1 ≤ a := by exact_mod_cast hab
    rw [abs_lt] at h; linarith

theorem jc_first {K : ℕ} (x : RawState K) (k : Fin K) (h : ∃ q ∈ x.jobs, q.1 = k) :
    (jobCoordinates x (x.jobs.findIdx (fun q => decide (q.1 = k)))).2.2 = x.r k := by
  have hi : x.jobs.findIdx (fun q => decide (q.1 = k)) < x.jobs.length :=
    List.findIdx_lt_length_of_exists (by simpa using h)
  have hk : (x.jobs[x.jobs.findIdx (fun q => decide (q.1 = k))]'hi).1 = k := by
    have := List.findIdx_getElem (xs := x.jobs) (p := fun q => decide (q.1 = k)) (w := hi)
    simpa using this
  unfold jobCoordinates
  rw [List.getElem?_eq_getElem hi]
  dsimp only
  rw [if_neg, hk]
  rintro ⟨q', hq', hq'k⟩
  rw [List.mem_take_iff_getElem] at hq'
  obtain ⟨j, hj, rfl⟩ := hq'
  have hj' : j < x.jobs.findIdx (fun q => decide (q.1 = k)) := lt_of_lt_of_le hj (min_le_left _ _)
  have := List.not_of_lt_findIdx hj'
  rw [hk] at hq'k
  simp [hq'k] at this

theorem jc_fst {K : ℕ} (x : RawState K) (i : ℕ) :
    (jobCoordinates x i).1 = match x.jobs[i]? with
      | none => 0 | some q => ((q.1.val + 1 : ℕ) : ℝ) := by
  unfold jobCoordinates
  cases x.jobs[i]? <;> rfl

theorem term_le_dist {K : ℕ} (x y : RawState K) (i : ℕ)
    (hi : i < max x.jobs.length y.jobs.length) :
    min 1 (|((jobCoordinates x i).1 - (jobCoordinates y i).1)| +
      |((jobCoordinates x i).2.1 - (jobCoordinates y i).2.1)| +
      |((jobCoordinates x i).2.2 - (jobCoordinates y i).2.2)|) ≤ stateDistance x y := by
  unfold stateDistance
  have h1 := Finset.single_le_sum (s := Finset.range (max x.jobs.length y.jobs.length))
    (f := fun i => min 1 (|((jobCoordinates x i).1 - (jobCoordinates y i).1)| +
      |((jobCoordinates x i).2.1 - (jobCoordinates y i).2.1)| +
      |((jobCoordinates x i).2.2 - (jobCoordinates y i).2.2)|))
    (fun j _ => le_min zero_le_one (by positivity)) (Finset.mem_range.2 hi)
  have h2 : 0 ≤ ∑ k, |x.u k - y.u k| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have h3 : 0 ≤ ∑ k, |x.v k - y.v k| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  linarith

theorem stateDistance_nonneg {K : ℕ} (x y : RawState K) : 0 ≤ stateDistance x y := by
  unfold stateDistance
  have h1 : 0 ≤ ∑ i ∈ Finset.range (max x.jobs.length y.jobs.length),
    min 1 (|((jobCoordinates x i).1 - (jobCoordinates y i).1)| +
      |((jobCoordinates x i).2.1 - (jobCoordinates y i).2.1)| +
      |((jobCoordinates x i).2.2 - (jobCoordinates y i).2.2)|) :=
    Finset.sum_nonneg (fun j _ => le_min zero_le_one (by positivity))
  have h2 : 0 ≤ ∑ k, |x.u k - y.u k| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have h3 : 0 ≤ ∑ k, |x.v k - y.v k| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  linarith

theorem small_of_dist {K : ℕ} (x y : RawState K) (h : stateDistance x y < 1) (i : ℕ)
    (hi : i < max x.jobs.length y.jobs.length) :
    |((jobCoordinates x i).1 - (jobCoordinates y i).1)| +
      |((jobCoordinates x i).2.1 - (jobCoordinates y i).2.1)| +
      |((jobCoordinates x i).2.2 - (jobCoordinates y i).2.2)| ≤ stateDistance x y := by
  have := term_le_dist x y i hi
  have hlt : min 1 (|((jobCoordinates x i).1 - (jobCoordinates y i).1)| +
      |((jobCoordinates x i).2.1 - (jobCoordinates y i).2.1)| +
      |((jobCoordinates x i).2.2 - (jobCoordinates y i).2.2)|) < 1 := lt_of_le_of_lt this h
  rw [min_lt_iff] at hlt
  rcases hlt with h' | h'
  · exact absurd h' (lt_irrefl 1)
  · rwa [min_eq_right h'.le] at this

theorem cls_eq {K : ℕ} (x y : RawState K) (h : stateDistance x y < 1) :
    x.jobs.map Prod.fst = y.jobs.map Prod.fst := by
  apply List.ext_getElem?
  intro i
  rw [List.getElem?_map, List.getElem?_map]
  by_cases hi : i < max x.jobs.length y.jobs.length
  · have hs := small_of_dist x y h i hi
    have h1 : |((jobCoordinates x i).1 - (jobCoordinates y i).1)| < 1 := by
      have : 0 ≤ |((jobCoordinates x i).2.1 - (jobCoordinates y i).2.1)| := abs_nonneg _
      have : 0 ≤ |((jobCoordinates x i).2.2 - (jobCoordinates y i).2.2)| := abs_nonneg _
      linarith
    rw [jc_fst, jc_fst] at h1
    have hpos : ∀ n : ℕ, (1:ℝ) ≤ ((n + 1 : ℕ) : ℝ) := fun n => by exact_mod_cast Nat.succ_pos n
    match hx : x.jobs[i]?, hy : y.jobs[i]? with
    | none, none => rfl
    | none, some q' =>
      rw [hx, hy] at h1
      dsimp only at h1
      rw [abs_lt] at h1; linarith [h1.1, hpos q'.1.val]
    | some q, none =>
      rw [hx, hy] at h1
      dsimp only at h1
      rw [abs_lt] at h1; linarith [h1.2, hpos q.1.val]
    | some q, some q' =>
      rw [hx, hy] at h1
      dsimp only at h1
      have := nat_eq_of_abs_lt h1
      simp only [Option.map_some, Option.some.injEq]
      exact Fin.ext (by omega)
  · push Not at hi
    rw [List.getElem?_eq_none (le_trans (le_max_left _ _) hi),
      List.getElem?_eq_none (le_trans (le_max_right _ _) hi)]

theorem exists_class_iff {K : ℕ} (x y : RawState K) (hc : x.jobs.map Prod.fst = y.jobs.map Prod.fst)
    (k : Fin K) : (∃ q ∈ x.jobs, q.1 = k) ↔ (∃ q ∈ y.jobs, q.1 = k) := by
  have : k ∈ x.jobs.map Prod.fst ↔ k ∈ y.jobs.map Prod.fst := by rw [hc]
  simpa [List.mem_map] using this

theorem queueCount_eq_zero_iff {K : ℕ} (x : RawState K) (k : Fin K) :
    queueCount x k = 0 ↔ ¬ ∃ q ∈ x.jobs, q.1 = k := by
  unfold queueCount
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
  constructor
  · rintro h ⟨q, hq, rfl⟩; simpa using h q hq
  · intro h q hq hqk; exact h ⟨q, hq, by simpa using hqk⟩

theorem r_lip {K J : ℕ} (p : Parameters K J) (x y : RawState K) (hx : ValidState p x)
    (hy : ValidState p y) (h : stateDistance x y < 1) (k : Fin K) :
    |x.r k - y.r k| ≤ stateDistance x y := by
  have hc := cls_eq x y h
  by_cases hk : ∃ q ∈ x.jobs, q.1 = k
  · have hk' := (exists_class_iff x y hc k).1 hk
    have hidx : y.jobs.findIdx (fun q => decide (q.1 = k)) =
        x.jobs.findIdx (fun q => decide (q.1 = k)) := by
      have e1 := List.findIdx_map x.jobs Prod.fst (fun a => decide (a = k))
      have e2 := List.findIdx_map y.jobs Prod.fst (fun a => decide (a = k))
      rw [hc] at e1
      exact e2.symm.trans e1
    have hi : x.jobs.findIdx (fun q => decide (q.1 = k)) < max x.jobs.length y.jobs.length :=
      lt_of_lt_of_le (List.findIdx_lt_length_of_exists (by simpa using hk)) (le_max_left _ _)
    have hs := small_of_dist x y h _ hi
    rw [jc_first x k hk, ← hidx, jc_first y k hk', hidx] at hs
    have : 0 ≤ |((jobCoordinates x (x.jobs.findIdx (fun q => decide (q.1 = k)))).1 -
        (jobCoordinates y (x.jobs.findIdx (fun q => decide (q.1 = k)))).1)| := abs_nonneg _
    have : 0 ≤ |((jobCoordinates x (x.jobs.findIdx (fun q => decide (q.1 = k)))).2.1 -
        (jobCoordinates y (x.jobs.findIdx (fun q => decide (q.1 = k)))).2.1)| := abs_nonneg _
    linarith
  · have hk' : ¬ ∃ q ∈ y.jobs, q.1 = k := fun h' => hk ((exists_class_iff x y hc k).2 h')
    have h1 := hx.2.2.2.1 k
    have h2 := hy.2.2.2.1 k
    rw [if_pos ((queueCount_eq_zero_iff x k).2 hk)] at h1
    rw [if_pos ((queueCount_eq_zero_iff y k).2 hk')] at h2
    rw [h1.2, h2.2]; simpa using stateDistance_nonneg x y

end BQ4_FL

namespace BQ4_FL

open BramsonQueueing.FIFOKelly
open Filter Set Topology MeasureTheory intervalIntegral

section Net

variable {K J : ℕ} {S Ω : Type} [MetricSpace S]
    [MeasurableSpace S] [BorelSpace S] [LocallyCompactSpace S]
    [TopologicalSpace.SeparableSpace S] [MeasurableSpace Ω] (N : HLNetwork K J S Ω)

theorem cont_r (k : Fin K) : Continuous (fun y : S => (N.coordinates y).val.r k) := by
  rw [Metric.continuous_iff]
  intro b ε hε
  refine ⟨min ε 1, lt_min hε one_pos, fun a ha => ?_⟩
  rw [N.metric_eq] at ha
  rw [Real.dist_eq]
  have h1 : stateDistance (N.coordinates a).val (N.coordinates b).val < 1 :=
    lt_of_lt_of_le ha (min_le_right _ _)
  have := r_lip N.parameters _ _ (N.coordinates a).property (N.coordinates b).property h1 k
  exact lt_of_le_of_lt this (lt_of_lt_of_le ha (min_le_left _ _))

theorem meas_r (x : S) (ω : Ω) (k : Fin K) :
    Measurable (fun s : ℝ => (stateAt N x ω s).r k) := by
  have h1 : Measurable (fun s : ℝ => N.process.path x (Real.toNNReal s) ω) :=
    (N.process.joint_path x).comp (measurable_real_toNNReal.prodMk measurable_const)
  exact (cont_r N k).measurable.comp h1

theorem r_bounds (x : S) (ω : Ω) (s : ℝ) (k : Fin K) :
    0 ≤ (stateAt N x ω s).r k ∧ (stateAt N x ω s).r k ≤ 1 := by
  have h := (N.coordinates (N.process.path x (Real.toNNReal s) ω)).property.2.2.2.1 k
  unfold stateAt
  split_ifs at h with h'
  · rw [h.2]; norm_num
  · exact ⟨h.2.1, h.2.2⟩

theorem station_sum (x : S) (ω : Ω) (s : ℝ) (j : Fin J) :
    (∑ k, if N.parameters.data.p k = j then (stateAt N x ω s).r k else 0) =
      if ∃ q ∈ (stateAt N x ω s).jobs, N.parameters.data.p q.1 = j then 1 else 0 :=
  (N.coordinates (N.process.path x (Real.toNNReal s) ω)).property.2.2.2.2 j

theorem r_ii (x : S) (ω : Ω) (k : Fin K) (a b : ℝ) :
    IntervalIntegrable (fun s : ℝ => (stateAt N x ω s).r k) volume a b := by
  refine (intervalIntegrable_const (c := (1:ℝ))).mono_fun
    (meas_r N x ω k).aestronglyMeasurable ?_
  refine Eventually.of_forall (fun s => ?_)
  have := r_bounds N x ω s k
  simp only [Real.norm_eq_abs, abs_one]
  rw [abs_of_nonneg this.1]; exact this.2

theorem T_eq (x : S) (ω : Ω) (t : ℝ) (k : Fin K) :
    (networkPaths N x ω).T t k = ∫ s in (0:ℝ)..t, (stateAt N x ω s).r k := rfl

theorem T_zero (x : S) (ω : Ω) (k : Fin K) : (networkPaths N x ω).T 0 k = 0 := by
  rw [T_eq]; simp

theorem T_sub (x : S) (ω : Ω) (s t : ℝ) (k : Fin K) :
    (networkPaths N x ω).T t k - (networkPaths N x ω).T s k =
      ∫ r in s..t, (stateAt N x ω r).r k := by
  rw [T_eq, T_eq]
  exact integral_interval_sub_left (r_ii N x ω k 0 t) (r_ii N x ω k 0 s)

theorem T_lip (x : S) (ω : Ω) (s t : ℝ) (hst : s ≤ t) (k : Fin K) :
    0 ≤ (networkPaths N x ω).T t k - (networkPaths N x ω).T s k ∧
    (networkPaths N x ω).T t k - (networkPaths N x ω).T s k ≤ t - s := by
  rw [T_sub]
  constructor
  · exact integral_nonneg hst (fun r _ => (r_bounds N x ω r k).1)
  · have := integral_mono_on hst (r_ii N x ω k s t) (intervalIntegrable_const (c := (1:ℝ)))
      (fun r _ => (r_bounds N x ω r k).2)
    simpa using this

theorem T_station_sub (x : S) (ω : Ω) (s t : ℝ) (j : Fin J) :
    (∑ k, if N.parameters.data.p k = j then
      (networkPaths N x ω).T t k - (networkPaths N x ω).T s k else 0) =
      ∫ r in s..t, (∑ k, if N.parameters.data.p k = j then (stateAt N x ω r).r k else 0) := by
  rw [intervalIntegral.integral_finsetSum]
  · refine Finset.sum_congr rfl (fun k _ => ?_)
    split_ifs
    · exact T_sub N x ω s t k
    · simp
  · intro k _
    split_ifs
    · exact r_ii N x ω k s t
    · exact intervalIntegrable_const

theorem station_le_one (x : S) (ω : Ω) (s : ℝ) (j : Fin J) :
    0 ≤ (∑ k, if N.parameters.data.p k = j then (stateAt N x ω s).r k else 0) ∧
    (∑ k, if N.parameters.data.p k = j then (stateAt N x ω s).r k else 0) ≤ 1 := by
  rw [station_sum]; split_ifs <;> norm_num

theorem T_station_lip (x : S) (ω : Ω) (s t : ℝ) (hst : s ≤ t) (j : Fin J) :
    0 ≤ (∑ k, if N.parameters.data.p k = j then
      (networkPaths N x ω).T t k - (networkPaths N x ω).T s k else 0) ∧
    (∑ k, if N.parameters.data.p k = j then
      (networkPaths N x ω).T t k - (networkPaths N x ω).T s k else 0) ≤ t - s := by
  rw [T_station_sub]
  constructor
  · exact integral_nonneg hst (fun r _ => (station_le_one N x ω r j).1)
  · have := integral_mono_on hst ?_ (intervalIntegrable_const (μ := volume) (c := (1:ℝ)))
      (fun r _ => (station_le_one N x ω r j).2)
    · simpa using this
    · refine (intervalIntegrable_const (μ := volume) (c := (1:ℝ))).mono_fun ?_ ?_
      · refine (Finset.measurable_sum _ (fun k _ => ?_)).aestronglyMeasurable
        by_cases h : N.parameters.data.p k = j
        · simpa [h] using meas_r N x ω k
        · simp [h]
      · refine Eventually.of_forall (fun r => ?_)
        have := station_le_one N x ω r j
        simp only [Real.norm_eq_abs, abs_one]
        rw [abs_of_nonneg this.1]; exact this.2

theorem Y_eq (x : S) (ω : Ω) (t : ℝ) (j : Fin J) :
    (networkPaths N x ω).Y t j =
      t - ∑ k, if N.parameters.data.p k = j then (networkPaths N x ω).T t k else 0 := rfl

theorem Y_sub (x : S) (ω : Ω) (s t : ℝ) (j : Fin J) :
    (networkPaths N x ω).Y t j - (networkPaths N x ω).Y s j = (t - s) -
      ∑ k, if N.parameters.data.p k = j then
        (networkPaths N x ω).T t k - (networkPaths N x ω).T s k else 0 := by
  rw [Y_eq, Y_eq]
  have : (∑ k, if N.parameters.data.p k = j then
        (networkPaths N x ω).T t k - (networkPaths N x ω).T s k else 0) =
      (∑ k, if N.parameters.data.p k = j then (networkPaths N x ω).T t k else 0) -
      (∑ k, if N.parameters.data.p k = j then (networkPaths N x ω).T s k else 0) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    split_ifs <;> simp
  rw [this]; ring

theorem Y_mono (x : S) (ω : Ω) (s t : ℝ) (hst : s ≤ t) (j : Fin J) :
    (networkPaths N x ω).Y s j ≤ (networkPaths N x ω).Y t j := by
  have h1 := Y_sub N x ω s t j
  have h2 := (T_station_lip N x ω s t hst j).2
  linarith

theorem Y_zero (x : S) (ω : Ω) (j : Fin J) : (networkPaths N x ω).Y 0 j = 0 := by
  rw [Y_eq]; simp [T_zero]

theorem Y_nonneg (x : S) (ω : Ω) (t : ℝ) (ht : 0 ≤ t) (j : Fin J) :
    0 ≤ (networkPaths N x ω).Y t j := by
  have := Y_mono N x ω 0 t ht j
  rwa [Y_zero] at this

theorem Y_flat (x : S) (ω : Ω) (s t : ℝ) (hst : s ≤ t) (j : Fin J)
    (hbusy : ∀ r ∈ Icc s t, ∃ q ∈ (stateAt N x ω r).jobs, N.parameters.data.p q.1 = j) :
    (networkPaths N x ω).Y t j = (networkPaths N x ω).Y s j := by
  have h1 := Y_sub N x ω s t j
  rw [T_station_sub] at h1
  have : (∫ r in s..t, (∑ k, if N.parameters.data.p k = j then (stateAt N x ω r).r k else 0)) =
      ∫ r in s..t, (1:ℝ) := by
    refine integral_congr (fun r hr => ?_)
    rw [uIcc_of_le hst] at hr
    rw [station_sum, if_pos (hbusy r hr)]
  rw [this] at h1
  simp at h1
  linarith

theorem A_eq (x : S) (ω : Ω) (t : ℝ) (k : Fin K) :
    (networkPaths N x ω).A t k = ((externalAt N x ω t k +
      ∑ l, routingCount N.primitives ω l k (departedAt N x ω t l) : ℕ) : ℝ) := rfl

theorem D_eq (x : S) (ω : Ω) (t : ℝ) (k : Fin K) :
    (networkPaths N x ω).D t k = (departedAt N x ω t k : ℝ) := rfl

theorem Z_eq (x : S) (ω : Ω) (t : ℝ) (k : Fin K) :
    (networkPaths N x ω).Z t k = (queueCount (stateAt N x ω t) k : ℝ) := rfl

theorem W_eq (x : S) (ω : Ω) (t : ℝ) (j : Fin J) :
    (networkPaths N x ω).W t j = ∑ k, if N.parameters.data.p k = j then
      cumulativeService N.primitives ω (N.coordinates x).val k
        (queueCount (N.coordinates x).val k + (externalAt N x ω t k +
          ∑ l, routingCount N.primitives ω l k (departedAt N x ω t l))) -
        (networkPaths N x ω).T t k else 0 := rfl

theorem nat_bal (x : S) (ω : Ω) (hQ : QNEquations N x ω) (t : ℝ) (ht : 0 ≤ t) (k : Fin K) :
    queueCount (N.coordinates x).val k + (externalAt N x ω t k +
      ∑ l, routingCount N.primitives ω l k (departedAt N x ω t l)) =
    queueCount (stateAt N x ω t) k + departedAt N x ω t k := by
  have h := (hQ.2 t ht k).1
  have : ((queueCount (N.coordinates x).val k + (externalAt N x ω t k +
      ∑ l, routingCount N.primitives ω l k (departedAt N x ω t l)) : ℕ) : ℝ) =
      ((queueCount (stateAt N x ω t) k + departedAt N x ω t k : ℕ) : ℝ) := by
    push_cast; linarith
  exact_mod_cast this

theorem Z_zero (x : S) (ω : Ω) (hQ : QNEquations N x ω) (k : Fin K) :
    (networkPaths N x ω).Z 0 k = (queueCount (N.coordinates x).val k : ℝ) := by
  rw [Z_eq, hQ.1]

theorem Z_bal (x : S) (ω : Ω) (hQ : QNEquations N x ω) (t : ℝ) (ht : 0 ≤ t) (k : Fin K) :
    (networkPaths N x ω).Z t k = (networkPaths N x ω).Z 0 k + (networkPaths N x ω).A t k -
      (networkPaths N x ω).D t k := by
  have h := nat_bal N x ω hQ t ht k
  rw [Z_zero N x ω hQ, A_eq, D_eq, Z_eq]
  have : ((queueCount (N.coordinates x).val k + (externalAt N x ω t k +
      ∑ l, routingCount N.primitives ω l k (departedAt N x ω t l)) : ℕ) : ℝ) =
      ((queueCount (stateAt N x ω t) k + departedAt N x ω t k : ℕ) : ℝ) := by rw [h]
  push_cast at this ⊢; linarith

theorem cumS_succ_ge {Ω' : Type} (U : Primitives K Ω') (ω : Ω') (y : RawState K) (k : Fin K)
    (hd : ∀ n, 0 < U.draw 1 k n ω) (hv : queueCount y k ≠ 0 → 0 < y.v k) (n : ℕ) :
    cumulativeService U ω y k n < cumulativeService U ω y k (n + 1) := by
  unfold cumulativeService
  by_cases h0 : queueCount y k = 0
  · simp only [h0, if_true]
    rw [Finset.sum_range_succ]; linarith [hd n]
  · simp only [h0, if_false]
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn; simp; exact hv h0
    · simp only [Nat.add_sub_cancel, Nat.add_eq_zero_iff, one_ne_zero, and_false, if_false,
        (Nat.pos_iff_ne_zero.1 hn), if_false]
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      simp only [Nat.add_sub_cancel]
      rw [Finset.sum_range_succ]; linarith [hd m]

theorem cumS_mono {Ω' : Type} (U : Primitives K Ω') (ω : Ω') (y : RawState K) (k : Fin K)
    (hd : ∀ n, 0 < U.draw 1 k n ω) (hv : queueCount y k ≠ 0 → 0 < y.v k) :
    Monotone (cumulativeService U ω y k) :=
  monotone_nat_of_le_succ (fun n => (cumS_succ_ge U ω y k hd hv n).le)

theorem x0_v_pos (x : S) (k : Fin K) :
    queueCount (N.coordinates x).val k ≠ 0 → 0 < (N.coordinates x).val.v k := by
  intro h
  have := (N.coordinates x).property.2.2.2.1 k
  rw [if_neg h] at this; exact this.1

theorem W_term_nonneg (x : S) (ω : Ω) (hg : GoodPrimitives N.parameters N.primitives ω)
    (hQ : QNEquations N x ω) (t : ℝ) (ht : 0 ≤ t) (k : Fin K) :
    0 ≤ cumulativeService N.primitives ω (N.coordinates x).val k
        (queueCount (N.coordinates x).val k + (externalAt N x ω t k +
          ∑ l, routingCount N.primitives ω l k (departedAt N x ω t l))) -
        (networkPaths N x ω).T t k := by
  rw [nat_bal N x ω hQ t ht k]
  have hq := hQ.2 t ht k
  have hmono := cumS_mono N.primitives ω (N.coordinates x).val k (hg.2.1 k) (x0_v_pos N x k)
  by_cases hz : queueCount (stateAt N x ω t) k = 0
  · rw [hz, zero_add, hq.2.2.2.2.1 hz]; simp
  · have h1 := hmono (show departedAt N x ω t k + 1 ≤
      queueCount (stateAt N x ω t) k + departedAt N x ω t k by omega)
    linarith [hq.2.2.2.1.2]

theorem W_nonneg (x : S) (ω : Ω) (hg : GoodPrimitives N.parameters N.primitives ω)
    (hQ : QNEquations N x ω) (t : ℝ) (ht : 0 ≤ t) (j : Fin J) :
    0 ≤ (networkPaths N x ω).W t j := by
  rw [W_eq]
  refine Finset.sum_nonneg (fun k _ => ?_)
  split_ifs
  · exact W_term_nonneg N x ω hg hQ t ht k
  · exact le_rfl

theorem W_pos_busy (x : S) (ω : Ω) (hQ : QNEquations N x ω) (t : ℝ) (ht : 0 ≤ t) (j : Fin J)
    (hW : 0 < (networkPaths N x ω).W t j) :
    ∃ q ∈ (stateAt N x ω t).jobs, N.parameters.data.p q.1 = j := by
  by_contra hne
  push Not at hne
  have : (networkPaths N x ω).W t j = 0 := by
    rw [W_eq]
    refine Finset.sum_eq_zero (fun k _ => ?_)
    split_ifs with hk
    · have hz : queueCount (stateAt N x ω t) k = 0 := by
        rw [queueCount_eq_zero_iff]
        rintro ⟨q, hq, rfl⟩
        exact hne q hq hk
      rw [nat_bal N x ω hQ t ht k, hz, zero_add, ← (hQ.2 t ht k).2.2.2.2.1 hz]; ring
    · rfl
  linarith

theorem cumS_lin {Ω' : Type} (U : Primitives K Ω') (ω : Ω') (k : Fin K) (m : ℝ) (hm : 0 < m)
    (h : Tendsto (fun n : ℕ => (∑ i ∈ Finset.range n, U.draw 1 k i ω) / n) atTop (𝓝 m)) :
    ∀ ε, 0 < ε → ∃ C, 0 ≤ C ∧ ∀ (y : RawState K) (n : ℕ),
      |cumulativeService U ω y k n - m * n| ≤ ε * n + C + |y.v k| := by
  intro ε hε
  obtain ⟨C, hC0, hC⟩ := lin_bound h ε hε
  refine ⟨C + m, by linarith, fun y n => ?_⟩
  unfold cumulativeService
  have hv := abs_nonneg (y.v k)
  have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
  by_cases h0 : queueCount y k = 0
  · simp only [h0, if_true]; have := hC n; nlinarith
  · simp only [h0, if_false]
    rcases Nat.eq_zero_or_pos n with hn0 | hn0
    · subst hn0; simp; nlinarith
    · rw [if_neg (Nat.pos_iff_ne_zero.1 hn0)]
      have h1 := hC (n - 1)
      have e : ((n - 1 : ℕ) : ℝ) = n - 1 := by
        rw [Nat.cast_sub (by omega)]; simp
      rw [e] at h1
      have : y.v k + ∑ i ∈ Finset.range (n - 1), U.draw 1 k i ω - m * n =
          y.v k + (∑ i ∈ Finset.range (n - 1), U.draw 1 k i ω - m * (n - 1)) - m := by ring
      rw [this]
      have h2 := abs_add_three (y.v k) (∑ i ∈ Finset.range (n - 1), U.draw 1 k i ω - m * (n - 1))
        (-m)
      rw [abs_neg, abs_of_pos hm] at h2
      have : y.v k + (∑ i ∈ Finset.range (n - 1), U.draw 1 k i ω - m * (n - 1)) - m =
          y.v k + (∑ i ∈ Finset.range (n - 1), U.draw 1 k i ω - m * (n - 1)) + -m := by ring
      rw [this]
      nlinarith

theorem epoch_lin {Ω' : Type} (U : Primitives K Ω') (ω : Ω') (k : Fin K) (μ : ℝ) (hμ : 0 < μ)
    (h : Tendsto (fun n : ℕ => (∑ i ∈ Finset.range n, U.draw 0 k i ω) / n) atTop (𝓝 μ)) :
    ∀ ε, 0 < ε → ∃ C, 0 ≤ C ∧ ∀ (y : RawState K) (n : ℕ),
      |arrivalEpoch U ω y k n - μ * n| ≤ ε * n + C + |y.u k| := by
  intro ε hε
  obtain ⟨C, hC0, hC⟩ := lin_bound h ε hε
  refine ⟨C + μ, by linarith, fun y n => ?_⟩
  unfold arrivalEpoch
  have hv := abs_nonneg (y.u k)
  have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
  rcases Nat.eq_zero_or_pos n with hn0 | hn0
  · subst hn0; simp; nlinarith
  · rw [if_neg (Nat.pos_iff_ne_zero.1 hn0)]
    have h1 := hC (n - 1)
    have e : ((n - 1 : ℕ) : ℝ) = n - 1 := by
      rw [Nat.cast_sub (by omega)]; simp
    rw [e] at h1
    have h2 := abs_add_three (y.u k) (∑ i ∈ Finset.range (n - 1), U.draw 0 k i ω - μ * (n - 1))
      (-μ)
    rw [abs_neg, abs_of_pos hμ] at h2
    have : y.u k + ∑ i ∈ Finset.range (n - 1), U.draw 0 k i ω - μ * n =
        y.u k + (∑ i ∈ Finset.range (n - 1), U.draw 0 k i ω - μ * (n - 1)) + -μ := by ring
    rw [this]
    nlinarith

end Net

end BQ4_FL

namespace BQ4_FL

open BramsonQueueing.FIFOKelly
open Filter Set Topology MeasureTheory

section Sc

variable {K J : ℕ} {S Ω : Type} [MetricSpace S]
    [MeasurableSpace S] [BorelSpace S] [LocallyCompactSpace S]
    [TopologicalSpace.SeparableSpace S] [MeasurableSpace Ω] (N : HLNetwork K J S Ω)
    (ω : Ω) (hg : GoodPrimitives N.parameters N.primitives ω)
    (hQ : ∀ x, QNEquations N x ω) (a : ℕ → ℝ) (x : ℕ → S) (hadm : AdmissibleScaling N a x)

include hadm in
theorem c_v (k : Fin K) :
    Tendsto (fun n => |(N.coordinates (x n)).val.v k| / a n) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hadm.2.2.2.2
    (fun n => div_nonneg (abs_nonneg _) (hadm.1 n).le) (fun n => ?_)
  exact div_le_div_of_nonneg_right
    (Finset.single_le_sum (f := fun k => |(N.coordinates (x n)).val.v k|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ k)) (hadm.1 n).le

include hadm in
theorem c_u (k : Fin K) :
    Tendsto (fun n => |(N.coordinates (x n)).val.u k| / a n) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hadm.2.2.2.1
    (fun n => div_nonneg (abs_nonneg _) (hadm.1 n).le) (fun n => ?_)
  exact div_le_div_of_nonneg_right
    (Finset.single_le_sum (f := fun k => |(N.coordinates (x n)).val.u k|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ k)) (hadm.1 n).le

include hg hQ hadm in
theorem est_D (k : Fin K) :
    UCl (fun n t => (departedAt N (x n) ω (a n * t) k : ℝ) / a n)
      (fun n t => (networkPaths N (x n) ω).T (a n * t) k / (N.parameters.data.m k * a n)) := by
  refine inv_asymp (N.parameters.data.m_pos k) a hadm.1 hadm.2.1
    (fun n => |(N.coordinates (x n)).val.v k|) (fun n => abs_nonneg _) (c_v N a x hadm k)
    (fun n M => cumulativeService N.primitives ω (N.coordinates (x n)).val k M) ?_
    (fun n t => departedAt N (x n) ω (a n * t) k)
    (fun n t => (networkPaths N (x n) ω).T (a n * t) k) ?_
  · intro ε hε
    obtain ⟨C, hC0, hC⟩ := cumS_lin N.primitives ω k _ (N.parameters.data.m_pos k)
      (hg.2.2.2.2.1 k) ε hε
    exact ⟨C, hC0, fun n M => hC _ M⟩
  · intro n t ht
    have hat : 0 ≤ a n * t := mul_nonneg (hadm.1 n).le ht
    have hq := (hQ (x n)).2 (a n * t) hat k
    have hl := T_lip N (x n) ω 0 (a n * t) hat k
    rw [T_zero] at hl
    exact ⟨hq.2.2.2.1.1, hq.2.2.2.1.2, by linarith [hl.1], by linarith [hl.2]⟩

include hg hQ hadm in
theorem bD (k : Fin K) : ∀ R, 0 ≤ R → ∃ M, ∀ᶠ n in atTop, ∀ t ∈ Icc (0:ℝ) R,
    (departedAt N (x n) ω (a n * t) k : ℝ) ≤ M * a n := by
  intro R hR
  refine ⟨R / N.parameters.data.m k + 1, ?_⟩
  filter_upwards [est_D N ω hg hQ a x hadm k R hR 1 one_pos] with n hn t ht
  have h1 := hn t ht
  have han := hadm.1 n
  have hm := N.parameters.data.m_pos k
  have hat : 0 ≤ a n * t := mul_nonneg han.le ht.1
  have hl := T_lip N (x n) ω 0 (a n * t) hat k
  rw [T_zero] at hl
  have h2 : (networkPaths N (x n) ω).T (a n * t) k / (N.parameters.data.m k * a n) ≤
      R / N.parameters.data.m k := by
    rw [div_le_div_iff₀ (by positivity) hm]
    have : (networkPaths N (x n) ω).T (a n * t) k ≤ a n * R := by
      nlinarith [ht.2]
    nlinarith
  rw [abs_lt] at h1
  have h3 : (departedAt N (x n) ω (a n * t) k : ℝ) / a n ≤ R / N.parameters.data.m k + 1 := by
    linarith
  rwa [div_le_iff₀ han] at h3

include hg hQ hadm in
theorem est_E (k : Fin K) :
    UCl (fun n t => (externalAt N (x n) ω (a n * t) k : ℝ) / a n)
      (fun _ t => N.parameters.data.lam k * t) := by
  by_cases hl : 0 < N.parameters.data.lam k
  · have h := inv_asymp (inv_pos.2 hl) a hadm.1 hadm.2.1
      (fun n => |(N.coordinates (x n)).val.u k|) (fun n => abs_nonneg _) (c_u N a x hadm k)
      (fun n M => arrivalEpoch N.primitives ω (N.coordinates (x n)).val k M) ?_
      (fun n t => externalAt N (x n) ω (a n * t) k) (fun n t => a n * t) ?_
    · intro R hR ε hε
      filter_upwards [h R hR ε hε] with n hn t ht
      have := hn t ht
      have han := hadm.1 n
      have e : a n * t / ((N.parameters.data.lam k)⁻¹ * a n) = N.parameters.data.lam k * t := by
        field_simp
      rwa [e] at this
    · intro ε hε
      obtain ⟨C, hC0, hC⟩ := epoch_lin N.primitives ω k _ (inv_pos.2 hl) (hg.2.2.2.1 k hl) ε hε
      exact ⟨C, hC0, fun n M => hC _ M⟩
    · intro n t ht
      have hat : 0 ≤ a n * t := mul_nonneg (hadm.1 n).le ht
      have hq := ((hQ (x n)).2 (a n * t) hat k).2.1 hl
      exact ⟨hq.1, hq.2.1, hat, le_rfl⟩
  · have hl0 : N.parameters.data.lam k = 0 :=
      le_antisymm (not_lt.1 hl) (N.parameters.data.lam_nonneg k)
    intro R hR ε hε
    refine Eventually.of_forall (fun n t ht => ?_)
    have hat : 0 ≤ a n * t := mul_nonneg (hadm.1 n).le ht.1
    have := ((hQ (x n)).2 (a n * t) hat k).2.2.1 hl
    simp only [this, hl0]; simpa using hε

include hg hQ hadm in
theorem bE (k : Fin K) : ∀ R, 0 ≤ R → ∃ M, ∀ᶠ n in atTop, ∀ t ∈ Icc (0:ℝ) R,
    (externalAt N (x n) ω (a n * t) k : ℝ) ≤ M * a n := by
  intro R hR
  refine ⟨N.parameters.data.lam k * R + 1, ?_⟩
  filter_upwards [est_E N ω hg hQ a x hadm k R hR 1 one_pos] with n hn t ht
  have h1 := hn t ht
  have han := hadm.1 n
  have hl := N.parameters.data.lam_nonneg k
  rw [abs_lt] at h1
  have h3 : (externalAt N (x n) ω (a n * t) k : ℝ) / a n ≤ N.parameters.data.lam k * R + 1 := by
    nlinarith [ht.2]
  rwa [div_le_iff₀ han] at h3

theorem routing_le {Ω' : Type} (U : Primitives K Ω') (ω' : Ω') (l k : Fin K) (n : ℕ) :
    routingCount U ω' l k n ≤ n := by
  unfold routingCount
  exact le_trans (Finset.card_filter_le _ _) (by simp)

include hg hQ hadm in
theorem est_R (l k : Fin K) :
    UCl (fun n t => (routingCount N.primitives ω l k (departedAt N (x n) ω (a n * t) l) : ℝ) / a n)
      (fun n t => N.parameters.data.P l k * (departedAt N (x n) ω (a n * t) l : ℝ) / a n) := by
  refine lin_scaled a hadm.1 hadm.2.1 (fun _ => 0) (fun _ => le_rfl) (by simp)
    (fun _ M => (routingCount N.primitives ω l k M : ℝ)) ?_
    (fun n t => departedAt N (x n) ω (a n * t) l) (bD N ω hg hQ a x hadm l)
  intro ε hε
  obtain ⟨C, hC0, hC⟩ := lin_bound (hg.2.2.2.2.2 l k) ε hε
  exact ⟨C, hC0, fun n M => by simpa using hC M⟩

noncomputable def wArg (n : ℕ) (t : ℝ) (k : Fin K) : ℕ :=
  queueCount (N.coordinates (x n)).val k + (externalAt N (x n) ω (a n * t) k +
    ∑ l, routingCount N.primitives ω l k (departedAt N (x n) ω (a n * t) l))

include hg hQ hadm in
theorem bW (k : Fin K) : ∀ R, 0 ≤ R → ∃ M, ∀ᶠ n in atTop, ∀ t ∈ Icc (0:ℝ) R,
    (wArg N ω a x n t k : ℝ) ≤ M * a n := by
  intro R hR
  obtain ⟨B, hB⟩ := hadm.2.2.1
  obtain ⟨ME, hME⟩ := bE N ω hg hQ a x hadm k R hR
  choose MD hMD using fun l => bD N ω hg hQ a x hadm l R hR
  refine ⟨B + ME + ∑ l, MD l, ?_⟩
  have hall : ∀ᶠ n in atTop, ∀ l, ∀ t ∈ Icc (0:ℝ) R,
      (departedAt N (x n) ω (a n * t) l : ℝ) ≤ MD l * a n := eventually_all.2 hMD
  filter_upwards [hME, hall] with n hE hD t ht
  unfold wArg
  have han := hadm.1 n
  have h1 : (queueCount (N.coordinates (x n)).val k : ℝ) ≤ B * a n := by
    have := hB n
    rw [div_le_iff₀ han] at this
    have h' : queueCount (N.coordinates (x n)).val k ≤ (N.coordinates (x n)).val.jobs.length :=
      List.length_filter_le _ _
    have : (queueCount (N.coordinates (x n)).val k : ℝ) ≤ (N.coordinates (x n)).val.jobs.length :=
      by exact_mod_cast h'
    linarith
  have h2 : (∑ l, (routingCount N.primitives ω l k (departedAt N (x n) ω (a n * t) l) : ℝ)) ≤
      ∑ l, MD l * a n := by
    refine Finset.sum_le_sum (fun l _ => ?_)
    have := routing_le N.primitives ω l k (departedAt N (x n) ω (a n * t) l)
    have : (routingCount N.primitives ω l k (departedAt N (x n) ω (a n * t) l) : ℝ) ≤
        departedAt N (x n) ω (a n * t) l := by exact_mod_cast this
    linarith [hD l t ht]
  rw [← Finset.sum_mul] at h2
  push_cast
  have := hE t ht
  nlinarith

include hg hQ hadm in
theorem est_W (k : Fin K) :
    UCl (fun n t => cumulativeService N.primitives ω (N.coordinates (x n)).val k
        (wArg N ω a x n t k) / a n)
      (fun n t => N.parameters.data.m k * (wArg N ω a x n t k : ℝ) / a n) := by
  refine lin_scaled a hadm.1 hadm.2.1 (fun n => |(N.coordinates (x n)).val.v k|)
    (fun n => abs_nonneg _) (c_v N a x hadm k)
    (fun n M => cumulativeService N.primitives ω (N.coordinates (x n)).val k M) ?_
    (fun n t => wArg N ω a x n t k) (bW N ω hg hQ a x hadm k)
  intro ε hε
  obtain ⟨C, hC0, hC⟩ := cumS_lin N.primitives ω k _ (N.parameters.data.m_pos k)
    (hg.2.2.2.2.1 k) ε hε
  exact ⟨C, hC0, fun n M => hC _ M⟩

end Sc

end BQ4_FL

namespace BQ4_FL

open BramsonQueueing.FIFOKelly
open Filter Set Topology MeasureTheory

noncomputable def mkL {K J : ℕ} (p : Parameters K J) (Tb : ℝ → Fin K → ℝ) (zb : Fin K → ℝ) :
    SixPaths K J where
  A := fun t k => p.data.lam k * t + ∑ l, p.data.P l k * (Tb t l / p.data.m l)
  D := fun t k => Tb t k / p.data.m k
  T := Tb
  W := fun t j => ∑ k, if p.data.p k = j then
    p.data.m k * (zb k + (p.data.lam k * t + ∑ l, p.data.P l k * (Tb t l / p.data.m l))) -
      Tb t k else 0
  Y := fun t j => t - ∑ k, if p.data.p k = j then Tb t k else 0
  Z := fun t k => zb k + (p.data.lam k * t + ∑ l, p.data.P l k * (Tb t l / p.data.m l)) -
    Tb t k / p.data.m k

theorem UCl.congr_right {f g g' : ℕ → ℝ → ℝ} (h : UCl f g)
    (hg : ∀ n t, 0 ≤ t → g n t = g' n t) : UCl f g' := by
  intro R hR ε hε
  filter_upwards [h R hR ε hε] with n h1 t ht
  rw [← hg n t ht.1]; exact h1 t ht

theorem UC.of_tendsto {c : ℕ → ℝ} {z : ℝ} (h : Tendsto c atTop (𝓝 z)) :
    UC (fun n _ => c n) (fun _ => z) := by
  intro R hR ε hε
  have := (tendsto_iff_norm_sub_tendsto_zero.1 h).eventually (gt_mem_nhds hε)
  filter_upwards [this] with n hn t _
  simpa [Real.norm_eq_abs] using hn

theorem sUOC_of {K J : ℕ} (a : ℕ → ℝ) (X : ℕ → SixPaths K J) (L : SixPaths K J)
    (hA : ∀ k, UC (fun n t => (X n).A (a n * t) k / a n) (fun t => L.A t k))
    (hD : ∀ k, UC (fun n t => (X n).D (a n * t) k / a n) (fun t => L.D t k))
    (hT : ∀ k, UC (fun n t => (X n).T (a n * t) k / a n) (fun t => L.T t k))
    (hZ : ∀ k, UC (fun n t => (X n).Z (a n * t) k / a n) (fun t => L.Z t k))
    (hW : ∀ j, UC (fun n t => (X n).W (a n * t) j / a n) (fun t => L.W t j))
    (hY : ∀ j, UC (fun n t => (X n).Y (a n * t) j / a n) (fun t => L.Y t j)) :
    ScaledUOC a X L := by
  intro R hR ε hε
  have h1 : ∀ᶠ n in atTop, ∀ k, ∀ t ∈ Icc (0:ℝ) R,
      |(X n).A (a n*t) k / a n - L.A t k| < ε ∧
        |(X n).D (a n*t) k / a n - L.D t k| < ε ∧
        |(X n).T (a n*t) k / a n - L.T t k| < ε ∧
        |(X n).Z (a n*t) k / a n - L.Z t k| < ε := by
    rw [eventually_all]
    intro k
    filter_upwards [hA k R hR ε hε, hD k R hR ε hε, hT k R hR ε hε, hZ k R hR ε hε]
      with n a1 a2 a3 a4 t ht
    exact ⟨a1 t ht, a2 t ht, a3 t ht, a4 t ht⟩
  have h2 : ∀ᶠ n in atTop, ∀ j, ∀ t ∈ Icc (0:ℝ) R,
      |(X n).W (a n*t) j / a n - L.W t j| < ε ∧
        |(X n).Y (a n*t) j / a n - L.Y t j| < ε := by
    rw [eventually_all]
    intro j
    filter_upwards [hW j R hR ε hε, hY j R hR ε hε] with n a1 a2 t ht
    exact ⟨a1 t ht, a2 t ht⟩
  obtain ⟨n0, hn0⟩ := eventually_atTop.1 (h1.and h2)
  exact ⟨n0, fun n hn t ht => ⟨fun k => (hn0 n hn).1 k t ht, fun j => (hn0 n hn).2 j t ht⟩⟩

theorem UC_of_sUOC {K J : ℕ} {a : ℕ → ℝ} {X : ℕ → SixPaths K J} {L : SixPaths K J}
    (h : ScaledUOC a X L) :
    (∀ k, UC (fun n t => (X n).A (a n * t) k / a n) (fun t => L.A t k)) ∧
    (∀ k, UC (fun n t => (X n).D (a n * t) k / a n) (fun t => L.D t k)) ∧
    (∀ k, UC (fun n t => (X n).T (a n * t) k / a n) (fun t => L.T t k)) ∧
    (∀ k, UC (fun n t => (X n).Z (a n * t) k / a n) (fun t => L.Z t k)) ∧
    (∀ j, UC (fun n t => (X n).W (a n * t) j / a n) (fun t => L.W t j)) ∧
    (∀ j, UC (fun n t => (X n).Y (a n * t) j / a n) (fun t => L.Y t j)) := by
  refine ⟨fun k R hR ε hε => ?_, fun k R hR ε hε => ?_, fun k R hR ε hε => ?_,
    fun k R hR ε hε => ?_, fun j R hR ε hε => ?_, fun j R hR ε hε => ?_⟩ <;>
  · obtain ⟨n0, hn0⟩ := h R hR ε hε
    refine eventually_atTop.2 ⟨n0, fun n hn t ht => ?_⟩
    have := hn0 n hn t ht
    first
      | exact (this.1 k).1 | exact (this.1 k).2.1 | exact (this.1 k).2.2.1
      | exact (this.1 k).2.2.2 | exact (this.2 j).1 | exact (this.2 j).2

theorem transfer {K J : ℕ} (p : Parameters K J) (M L : SixPaths K J)
    (hM : (fifoModel p).Solution M)
    (hA : ∀ t, 0 ≤ t → L.A t = M.A t) (hD : ∀ t, 0 ≤ t → L.D t = M.D t)
    (hT : ∀ t, 0 ≤ t → L.T t = M.T t) (hW : ∀ t, 0 ≤ t → L.W t = M.W t)
    (hY : ∀ t, 0 ≤ t → L.Y t = M.Y t) (hZ : ∀ t, 0 ≤ t → L.Z t = M.Z t) :
    (fifoModel p).Solution L := by
  obtain ⟨⟨nA, nD, nT, nW, nY, nZ, iA, iD, iT, iY, A0, D0, T0, Y0, eA, eZ, eW, eY, nonid, eTD⟩,
    fifo⟩ := hM
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro t ht k; rw [hA t ht]; exact nA t ht k
  · intro t ht k; rw [hD t ht]; exact nD t ht k
  · intro t ht k; rw [hT t ht]; exact nT t ht k
  · intro t ht k; rw [hW t ht]; exact nW t ht k
  · intro t ht k; rw [hY t ht]; exact nY t ht k
  · intro t ht k; rw [hZ t ht]; exact nZ t ht k
  · intro k s hs t ht hst
    show L.A s k ≤ L.A t k
    rw [hA s hs, hA t ht]; exact iA k hs ht hst
  · intro k s hs t ht hst
    show L.D s k ≤ L.D t k
    rw [hD s hs, hD t ht]; exact iD k hs ht hst
  · intro k s hs t ht hst
    show L.T s k ≤ L.T t k
    rw [hT s hs, hT t ht]; exact iT k hs ht hst
  · intro k s hs t ht hst
    show L.Y s k ≤ L.Y t k
    rw [hY s hs, hY t ht]; exact iY k hs ht hst
  · rw [hA 0 le_rfl]; exact A0
  · rw [hD 0 le_rfl]; exact D0
  · rw [hT 0 le_rfl]; exact T0
  · rw [hY 0 le_rfl]; exact Y0
  · intro t ht k; rw [hA t ht, hD t ht]; exact eA t ht k
  · intro t ht k; rw [hZ t ht, hZ 0 le_rfl, hA t ht, hD t ht]; exact eZ t ht k
  · intro t ht j; rw [hW t ht, hZ 0 le_rfl, hA t ht, hT t ht]; exact eW t ht j
  · intro t ht j; rw [hT t ht, hY t ht]; exact eY t ht j
  · intro j α β hα hαβ hlt
    rw [hY α hα, hY β (le_trans hα hαβ)] at hlt
    obtain ⟨t, ht, h⟩ := nonid j α β hα hαβ hlt
    exact ⟨t, ht, by rw [hW t (le_trans hα ht.1)]; exact h⟩
  · intro t ht k; rw [hT t ht, hD t ht]; exact eTD t ht k
  · intro t ht k
    have hτ : 0 ≤ t + M.W t (p.data.p k) := add_nonneg ht (nW t ht _)
    show L.D (t + L.W t (p.data.p k)) k = L.Z 0 k + L.A t k
    rw [hW t ht, hZ 0 le_rfl, hA t ht, hD _ hτ]
    exact fifo t ht k

theorem UC.nonneg {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ} (h : UC f g) (hf : ∀ n t, 0 ≤ t → 0 ≤ f n t)
    (t : ℝ) (ht : 0 ≤ t) : 0 ≤ g t :=
  ge_of_tendsto' (h.tendsto t ht) (fun n => hf n t ht)

theorem UC.mono {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ} (h : UC f g)
    (hf : ∀ n s t, 0 ≤ s → s ≤ t → f n s ≤ f n t) : MonotoneOn g (Ici 0) := by
  intro s hs t ht hst
  exact le_of_tendsto_of_tendsto' (h.tendsto s hs) (h.tendsto t ht)
    (fun n => hf n s t hs hst)

section Conv

variable {K J : ℕ} {S Ω : Type} [MetricSpace S]
    [MeasurableSpace S] [BorelSpace S] [LocallyCompactSpace S]
    [TopologicalSpace.SeparableSpace S] [MeasurableSpace Ω] (N : HLNetwork K J S Ω)
    (ω : Ω) (hg : GoodPrimitives N.parameters N.primitives ω)
    (hQ : ∀ x, QNEquations N x ω) (a : ℕ → ℝ) (x : ℕ → S) (hadm : AdmissibleScaling N a x)

include hg hQ hadm in
theorem main_conv (Tb : ℝ → Fin K → ℝ) (zb : Fin K → ℝ)
    (hT : ∀ k, UC (fun n t => (networkPaths N (x n) ω).T (a n * t) k / a n) (fun t => Tb t k))
    (hz : ∀ k, Tendsto (fun n => (queueCount (N.coordinates (x n)).val k : ℝ) / a n) atTop
      (𝓝 (zb k))) :
    ScaledUOC a (fun n => networkPaths N (x n) ω) (mkL N.parameters Tb zb) := by
  have ha := hadm.1
  have hm := N.parameters.data.m_pos

  have hD : ∀ k, UC (fun n t => (networkPaths N (x n) ω).D (a n * t) k / a n)
      (fun t => Tb t k / N.parameters.data.m k) := by
    intro k
    have h1 := (est_D N ω hg hQ a x hadm k).congr_right (g' := fun n t =>
      1 / N.parameters.data.m k * ((networkPaths N (x n) ω).T (a n * t) k / a n))
      (fun n t _ => by have := ha n; have := hm k; field_simp)
    have h2 := UC.of_UCl ((hT k).const_mul (1 / N.parameters.data.m k)) h1
    exact h2.congr (fun n t _ => rfl) (fun t _ => by field_simp)

  have hE : ∀ k, UC (fun n t => (externalAt N (x n) ω (a n * t) k : ℝ) / a n)
      (fun t => N.parameters.data.lam k * t) :=
    fun k => UC.of_UCl (UC.of_eq (g := fun t => N.parameters.data.lam k * t))
      (est_E N ω hg hQ a x hadm k)

  have hR : ∀ l k, UC (fun n t =>
      (routingCount N.primitives ω l k (departedAt N (x n) ω (a n * t) l) : ℝ) / a n)
      (fun t => N.parameters.data.P l k * (Tb t l / N.parameters.data.m l)) := by
    intro l k
    have h1 := (est_R N ω hg hQ a x hadm l k).congr_right (g' := fun n t =>
      N.parameters.data.P l k * ((networkPaths N (x n) ω).D (a n * t) l / a n))
      (fun n t _ => by rw [D_eq]; ring)
    exact UC.of_UCl ((hD l).const_mul _) h1

  have hA : ∀ k, UC (fun n t => (networkPaths N (x n) ω).A (a n * t) k / a n)
      (fun t => (mkL N.parameters Tb zb).A t k) := by
    intro k
    have := (hE k).add (UC.sum Finset.univ (fun l _ => hR l k))
    refine this.congr (fun n t _ => ?_) (fun t _ => rfl)
    rw [A_eq]; push_cast; rw [add_div, Finset.sum_div]

  have hZ : ∀ k, UC (fun n t => (networkPaths N (x n) ω).Z (a n * t) k / a n)
      (fun t => (mkL N.parameters Tb zb).Z t k) := by
    intro k
    have := ((UC.of_tendsto (hz k)).add (hA k)).sub (hD k)
    refine this.congr (fun n t ht => ?_) (fun t _ => rfl)
    have hat : 0 ≤ a n * t := mul_nonneg (ha n).le ht
    rw [Z_bal N (x n) ω (hQ (x n)) _ hat k, Z_zero N (x n) ω (hQ (x n)) k]
    ring

  have hCS : ∀ k, UC (fun n t => cumulativeService N.primitives ω (N.coordinates (x n)).val k
        (wArg N ω a x n t k) / a n)
      (fun t => N.parameters.data.m k * (zb k + (mkL N.parameters Tb zb).A t k)) := by
    intro k
    have h1 := (est_W N ω hg hQ a x hadm k).congr_right (g' := fun n t =>
      N.parameters.data.m k * ((queueCount (N.coordinates (x n)).val k : ℝ) / a n +
        (networkPaths N (x n) ω).A (a n * t) k / a n))
      (fun n t _ => by unfold wArg; rw [A_eq]; push_cast; ring)
    exact UC.of_UCl (((UC.of_tendsto (hz k)).add (hA k)).const_mul _) h1
  have hW : ∀ j, UC (fun n t => (networkPaths N (x n) ω).W (a n * t) j / a n)
      (fun t => (mkL N.parameters Tb zb).W t j) := by
    intro j
    have := UC.sum Finset.univ (fun k _ =>
      ((hCS k).sub (hT k)).ite (N.parameters.data.p k = j))
    refine this.congr (fun n t _ => ?_) (fun t _ => rfl)
    rw [W_eq, Finset.sum_div]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    split_ifs
    · unfold wArg; ring
    · simp
  have hY : ∀ j, UC (fun n t => (networkPaths N (x n) ω).Y (a n * t) j / a n)
      (fun t => (mkL N.parameters Tb zb).Y t j) := by
    intro j
    have := (UC.of_eq (g := fun t => t)).sub
      (UC.sum Finset.univ (fun k _ => (hT k).ite (N.parameters.data.p k = j)))
    refine this.congr (fun n t _ => ?_) (fun t _ => rfl)
    rw [Y_eq, sub_div, Finset.sum_div]
    have := ha n
    congr 1
    · field_simp
    · refine Finset.sum_congr rfl (fun k _ => ?_)
      split_ifs <;> simp
  exact sUOC_of a _ _ hA hD hT hZ hW hY

end Conv

end BQ4_FL

namespace BQ4_FL

open BramsonQueueing.FIFOKelly
open Filter Set Topology MeasureTheory

section SolSec

variable {K J : ℕ} {S Ω : Type} [MetricSpace S]
    [MeasurableSpace S] [BorelSpace S] [LocallyCompactSpace S]
    [TopologicalSpace.SeparableSpace S] [MeasurableSpace Ω] (N : HLNetwork K J S Ω)
    (ω : Ω) (hg : GoodPrimitives N.parameters N.primitives ω)
    (hQ : ∀ x, QNEquations N x ω) (a : ℕ → ℝ) (x : ℕ → S) (hadm : AdmissibleScaling N a x)

include hg hQ hadm in
theorem mkL_sol (hF : ∀ x, FIFO N.parameters (networkPaths N x ω))
    (Tb : ℝ → Fin K → ℝ) (zb : Fin K → ℝ)
    (hS : ScaledUOC a (fun n => networkPaths N (x n) ω) (mkL N.parameters Tb zb)) :
    (fifoModel N.parameters).Solution (mkL N.parameters Tb zb) := by
  obtain ⟨hA, hD, hT, hZ, hW, hY⟩ := UC_of_sUOC hS
  have ha := hadm.1
  have hm := N.parameters.data.m_pos
  have hlam := N.parameters.data.lam_nonneg
  have hP := N.parameters.data.P_nonneg

  have T0 : ∀ k, Tb 0 k = 0 := by
    intro k
    have h := (hT k).tendsto 0 le_rfl
    simp only [mul_zero, T_zero, zero_div] at h
    exact (tendsto_nhds_unique h tendsto_const_nhds)
  have Tlip : ∀ k s t, 0 ≤ s → s ≤ t → 0 ≤ Tb t k - Tb s k ∧ Tb t k - Tb s k ≤ t - s := by
    intro k s t hs hst
    have ht : 0 ≤ t := le_trans hs hst
    have h := ((hT k).tendsto t ht).sub ((hT k).tendsto s hs)
    have hb : ∀ n, 0 ≤ (networkPaths N (x n) ω).T (a n * t) k / a n -
        (networkPaths N (x n) ω).T (a n * s) k / a n ∧
        (networkPaths N (x n) ω).T (a n * t) k / a n -
        (networkPaths N (x n) ω).T (a n * s) k / a n ≤ t - s := by
      intro n
      have han := ha n
      have hl := T_lip N (x n) ω (a n * s) (a n * t) (mul_le_mul_of_nonneg_left hst han.le) k
      rw [← sub_div]
      constructor
      · exact div_nonneg hl.1 han.le
      · rw [div_le_iff₀ han]; nlinarith [hl.2]
    exact ⟨ge_of_tendsto' h (fun n => (hb n).1), le_of_tendsto' h (fun n => (hb n).2)⟩
  have Tnn : ∀ k t, 0 ≤ t → 0 ≤ Tb t k := by
    intro k t ht
    have := (Tlip k 0 t le_rfl ht).1
    rwa [T0, sub_zero] at this
  have Tabs : ∀ k s t, 0 ≤ s → 0 ≤ t → |Tb t k - Tb s k| ≤ |t - s| := by
    intro k s t hs ht
    rcases le_total s t with hst | hst
    · have := Tlip k s t hs hst
      rw [abs_of_nonneg this.1, abs_of_nonneg (by linarith)]; exact this.2
    · have := Tlip k t s ht hst
      rw [abs_sub_comm, abs_sub_comm t, abs_of_nonneg this.1, abs_of_nonneg (by linarith)]
      exact this.2
  have Tcont : ∀ k, ContinuousOn (fun t => Tb t k) (Ici 0) := by
    intro k
    rw [Metric.continuousOn_iff]
    intro b hb ε hε
    refine ⟨ε, hε, fun c hc hcb => ?_⟩
    rw [Real.dist_eq] at hcb ⊢
    exact lt_of_le_of_lt (Tabs k b c hb hc) hcb
  have Znn : ∀ t, 0 ≤ t → ∀ k, 0 ≤ (mkL N.parameters Tb zb).Z t k := fun t ht k =>
    (hZ k).nonneg (fun n t _ => div_nonneg (by rw [Z_eq]; positivity) (ha n).le) t ht
  have Wnn : ∀ t, 0 ≤ t → ∀ j, 0 ≤ (mkL N.parameters Tb zb).W t j := fun t ht j =>
    (hW j).nonneg (fun n t ht => div_nonneg
      (W_nonneg N (x n) ω hg (hQ (x n)) _ (mul_nonneg (ha n).le ht) j) (ha n).le) t ht
  have Ynn : ∀ t, 0 ≤ t → ∀ j, 0 ≤ (mkL N.parameters Tb zb).Y t j := fun t ht j =>
    (hY j).nonneg (fun n t ht => div_nonneg
      (Y_nonneg N (x n) ω _ (mul_nonneg (ha n).le ht) j) (ha n).le) t ht
  have Ymono : ∀ j, MonotoneOn (fun t => (mkL N.parameters Tb zb).Y t j) (Ici 0) := fun j =>
    (hY j).mono (fun n s t _ hst => div_le_div_of_nonneg_right
      (Y_mono N (x n) ω _ _ (mul_le_mul_of_nonneg_left hst (ha n).le) j) (ha n).le)
  have A0 : ∀ k, (mkL N.parameters Tb zb).A 0 k = 0 := by
    intro k; simp [mkL, T0]
  have D0 : ∀ k, (mkL N.parameters Tb zb).D 0 k = 0 := by
    intro k; simp [mkL, T0]
  have Z0 : ∀ k, (mkL N.parameters Tb zb).Z 0 k = zb k := by
    intro k
    have h1 := A0 k; have h2 := D0 k
    simp only [mkL] at h1 h2 ⊢
    rw [h1, h2]; ring
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro t ht k
    exact add_nonneg (mul_nonneg (hlam k) ht) (Finset.sum_nonneg (fun l _ =>
      mul_nonneg (hP l k) (div_nonneg (Tnn l t ht) (hm l).le)))
  · intro t ht k; exact div_nonneg (Tnn k t ht) (hm k).le
  · intro t ht k; exact Tnn k t ht
  · exact Wnn
  · exact Ynn
  · exact Znn
  · intro k s hs t ht hst
    have hTm : ∀ l, Tb s l ≤ Tb t l := fun l => by linarith [(Tlip l s t hs hst).1]
    show N.parameters.data.lam k * s + ∑ l, N.parameters.data.P l k * (Tb s l / N.parameters.data.m l)
      ≤ N.parameters.data.lam k * t + ∑ l, N.parameters.data.P l k * (Tb t l / N.parameters.data.m l)
    exact add_le_add (mul_le_mul_of_nonneg_left hst (hlam k)) (Finset.sum_le_sum (fun l _ =>
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (hTm l) (hm l).le) (hP l k)))
  · intro k s hs t ht hst
    exact div_le_div_of_nonneg_right (by linarith [(Tlip k s t hs hst).1]) (hm k).le
  · intro k s hs t ht hst
    show Tb s k ≤ Tb t k
    linarith [(Tlip k s t hs hst).1]
  · exact Ymono
  · funext k; exact A0 k
  · funext k; exact D0 k
  · funext k; exact T0 k
  · funext j; simp [mkL, T0]
  · intro t _ k; rfl
  · intro t _ k
    rw [Z0 k]; rfl
  · intro t _ j
    simp only [Z0]; rfl
  · intro t _ j
    show (∑ k, if N.parameters.data.p k = j then Tb t k else 0) +
      (t - ∑ k, if N.parameters.data.p k = j then Tb t k else 0) = t
    ring
  · 
    intro j α β hα hαβ hlt
    by_contra hne
    push Not at hne
    have hpos : ∀ t ∈ Icc α β, 0 < (mkL N.parameters Tb zb).W t j := fun t ht =>
      lt_of_le_of_ne (Wnn t (le_trans hα ht.1) j) (Ne.symm (hne t ht))
    have hTc' : ∀ k, ContinuousOn (fun t => Tb t k) (Icc α β) := fun k =>
      (Tcont k).mono (fun t ht => le_trans hα ht.1)
    have hc : ContinuousOn (fun t => (mkL N.parameters Tb zb).W t j) (Icc α β) := by
      show ContinuousOn (fun t => ∑ k, if N.parameters.data.p k = j then
        N.parameters.data.m k * (zb k + (N.parameters.data.lam k * t +
          ∑ l, N.parameters.data.P l k * (Tb t l / N.parameters.data.m l))) - Tb t k else 0) _
      refine continuousOn_finsetSum _ (fun k _ => ?_)
      by_cases h : N.parameters.data.p k = j
      · simp only [h, if_true]
        exact (continuousOn_const.mul (continuousOn_const.add
          ((continuousOn_const.mul continuousOn_id).add (continuousOn_finsetSum _
            (fun l _ => continuousOn_const.mul ((hTc' l).div_const _)))))).sub (hTc' k)
      · simp only [h, if_false]; exact continuousOn_const
    obtain ⟨t0, ht0, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hαβ) hc
    have hδ := hpos t0 ht0
    have hβ : 0 ≤ β := le_trans hα hαβ
    have hε : 0 < min ((mkL N.parameters Tb zb).W t0 j / 2)
        (((mkL N.parameters Tb zb).Y β j - (mkL N.parameters Tb zb).Y α j) / 2) :=
      lt_min (by linarith) (by linarith)
    obtain ⟨n, hn1, hn2⟩ := ((hW j β hβ _ hε).and (hY j β hβ _ hε)).exists
    have hε1 := min_le_left ((mkL N.parameters Tb zb).W t0 j / 2)
        (((mkL N.parameters Tb zb).Y β j - (mkL N.parameters Tb zb).Y α j) / 2)
    have hε2 := min_le_right ((mkL N.parameters Tb zb).W t0 j / 2)
        (((mkL N.parameters Tb zb).Y β j - (mkL N.parameters Tb zb).Y α j) / 2)
    have han := ha n
    have hbusy : ∀ r ∈ Icc (a n * α) (a n * β),
        ∃ q ∈ (stateAt N (x n) ω r).jobs, N.parameters.data.p q.1 = j := by
      intro r hr
      have htr : a n * (r / a n) = r := by field_simp
      have ht : r / a n ∈ Icc α β := ⟨by rw [le_div_iff₀ han]; linarith [hr.1],
        by rw [div_le_iff₀ han]; linarith [hr.2]⟩
      have h1 := hn1 (r / a n) ⟨le_trans hα ht.1, ht.2⟩
      have hmt : (mkL N.parameters Tb zb).W t0 j ≤ (mkL N.parameters Tb zb).W (r / a n) j :=
        hmin ht
      dsimp only at h1
      rw [htr, abs_lt] at h1
      have h2 : 0 < (networkPaths N (x n) ω).W r j / a n := by linarith
      have h3 : 0 < (networkPaths N (x n) ω).W r j := by
        have := mul_pos h2 han
        rwa [div_mul_cancel₀ _ han.ne'] at this
      exact W_pos_busy N (x n) ω (hQ (x n)) r (by nlinarith [hr.1]) j h3
    have hflat := Y_flat N (x n) ω (a n * α) (a n * β)
      (mul_le_mul_of_nonneg_left hαβ han.le) j hbusy
    have e1 := hn2 α ⟨hα, hαβ⟩
    have e2 := hn2 β ⟨hβ, le_rfl⟩
    dsimp only at e1 e2
    rw [hflat] at e2
    rw [abs_lt] at e1 e2
    linarith
  · intro t _ k
    show Tb t k = N.parameters.data.m k * (Tb t k / N.parameters.data.m k)
    have := hm k; field_simp
  · 
    intro t ht k
    have hτ : 0 ≤ t + (mkL N.parameters Tb zb).W t (N.parameters.data.p k) :=
      add_nonneg ht (Wnn t ht _)
    let τn : ℕ → ℝ := fun n =>
      t + (networkPaths N (x n) ω).W (a n * t) (N.parameters.data.p k) / a n
    let u : ℕ → ℝ := fun n => (networkPaths N (x n) ω).D (a n * τn n) k / a n
    have hu1 : Tendsto u atTop (𝓝 ((mkL N.parameters Tb zb).Z 0 k +
        (mkL N.parameters Tb zb).A t k)) := by
      have e : ∀ n, u n = (networkPaths N (x n) ω).Z (a n * 0) k / a n +
          (networkPaths N (x n) ω).A (a n * t) k / a n := by
        intro n
        have han := ha n
        have h1 : a n * τn n = a n * t +
            (networkPaths N (x n) ω).W (a n * t) (N.parameters.data.p k) := by
          simp only [τn]; field_simp
        simp only [u]
        rw [h1, hF (x n) (a n * t) (mul_nonneg han.le ht) k, mul_zero, add_div]
      rw [show u = fun n => (networkPaths N (x n) ω).Z (a n * 0) k / a n +
          (networkPaths N (x n) ω).A (a n * t) k / a n from funext e]
      exact ((hZ k).tendsto 0 le_rfl).add ((hA k).tendsto t ht)
    have hu2 : Tendsto u atTop (𝓝 ((mkL N.parameters Tb zb).D
        (t + (mkL N.parameters Tb zb).W t (N.parameters.data.p k)) k)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      have hmk := hm k
      have hτn : Tendsto τn atTop
          (𝓝 (t + (mkL N.parameters Tb zb).W t (N.parameters.data.p k))) :=
        tendsto_const_nhds.add ((hW (N.parameters.data.p k)).tendsto t ht)
      have hρ : 0 < min 1 (ε * N.parameters.data.m k / 2) := lt_min one_pos (by positivity)
      have ev1 := hτn.eventually (Metric.ball_mem_nhds _ hρ)
      have ev2 := hD k (t + (mkL N.parameters Tb zb).W t (N.parameters.data.p k) + 1)
        (by linarith) (ε / 2) (by linarith)
      obtain ⟨N0, hN0⟩ := eventually_atTop.1 (ev1.and ev2)
      refine ⟨N0, fun n hn => ?_⟩
      obtain ⟨h1, h2⟩ := hN0 n hn
      rw [Real.dist_eq] at h1
      have hm1 := min_le_left 1 (ε * N.parameters.data.m k / 2)
      have hm2 := min_le_right 1 (ε * N.parameters.data.m k / 2)
      have hτn0 : 0 ≤ τn n := add_nonneg ht (div_nonneg
        (W_nonneg N (x n) ω hg (hQ (x n)) _ (mul_nonneg (ha n).le ht) _) (ha n).le)
      rw [abs_lt] at h1
      have h3 := h2 (τn n) ⟨hτn0, by linarith⟩
      have h4 : |(mkL N.parameters Tb zb).D (τn n) k - (mkL N.parameters Tb zb).D
          (t + (mkL N.parameters Tb zb).W t (N.parameters.data.p k)) k| < ε / 2 := by
        show |Tb (τn n) k / N.parameters.data.m k -
          Tb (t + (mkL N.parameters Tb zb).W t (N.parameters.data.p k)) k /
            N.parameters.data.m k| < ε / 2
        rw [← sub_div, abs_div, abs_of_pos hmk, div_lt_iff₀ hmk]
        have := Tabs k _ _ hτ hτn0
        have : |τn n - (t + (mkL N.parameters Tb zb).W t (N.parameters.data.p k))| <
            ε * N.parameters.data.m k / 2 := by rw [abs_lt]; constructor <;> linarith
        nlinarith
      rw [Real.dist_eq]
      have := abs_sub_le (u n) ((mkL N.parameters Tb zb).D (τn n) k)
        ((mkL N.parameters Tb zb).D (t + (mkL N.parameters Tb zb).W t (N.parameters.data.p k)) k)
      simp only [u] at this ⊢
      linarith
    exact tendsto_nhds_unique hu2 hu1

include hg hQ hadm in
theorem main_sol (hF : ∀ x, FIFO N.parameters (networkPaths N x ω)) (L : SixPaths K J)
    (hL : ScaledUOC a (fun n => networkPaths N (x n) ω) L) :
    (fifoModel N.parameters).Solution L := by
  obtain ⟨hLA, hLD, hLT, hLZ, hLW, hLY⟩ := UC_of_sUOC hL
  have hz : ∀ k, Tendsto (fun n => (queueCount (N.coordinates (x n)).val k : ℝ) / a n) atTop
      (𝓝 (L.Z 0 k)) := by
    intro k
    have h := (hLZ k).tendsto 0 le_rfl
    simp only [mul_zero] at h
    refine h.congr (fun n => ?_)
    rw [Z_zero N (x n) ω (hQ (x n)) k]
  have hM := main_conv N ω hg hQ a x hadm L.T (fun k => L.Z 0 k) hLT hz
  have hMs := mkL_sol N ω hg hQ a x hadm hF L.T (fun k => L.Z 0 k) hM
  obtain ⟨hMA, hMD, hMT, hMZ, hMW, hMY⟩ := UC_of_sUOC hM
  exact transfer _ _ _ hMs
    (fun t ht => funext fun k => UC.unique (hLA k) (hMA k) t ht)
    (fun t ht => funext fun k => UC.unique (hLD k) (hMD k) t ht)
    (fun t ht => funext fun k => UC.unique (hLT k) (hMT k) t ht)
    (fun t ht => funext fun j => UC.unique (hLW j) (hMW j) t ht)
    (fun t ht => funext fun j => UC.unique (hLY j) (hMY j) t ht)
    (fun t ht => funext fun k => UC.unique (hLZ k) (hMZ k) t ht)

end SolSec

theorem adm_comp {K J : ℕ} {S Ω : Type} [MetricSpace S]
    [MeasurableSpace S] [BorelSpace S] [LocallyCompactSpace S]
    [TopologicalSpace.SeparableSpace S] [MeasurableSpace Ω] (N : HLNetwork K J S Ω)
    {a : ℕ → ℝ} {x : ℕ → S} (hadm : AdmissibleScaling N a x) {i : ℕ → ℕ} (hi : StrictMono i) :
    AdmissibleScaling N (a ∘ i) (x ∘ i) := by
  obtain ⟨h1, h2, ⟨B, hB⟩, h4, h5⟩ := hadm
  exact ⟨fun n => h1 (i n), h2.comp hi.tendsto_atTop, ⟨B, fun n => hB (i n)⟩,
    h4.comp hi.tendsto_atTop, h5.comp hi.tendsto_atTop⟩

theorem fifo_associated_main {K J : ℕ} {S Ω : Type} [MetricSpace S]
    [MeasurableSpace S] [BorelSpace S] [LocallyCompactSpace S]
    [TopologicalSpace.SeparableSpace S] [MeasurableSpace Ω] (N : HLNetwork K J S Ω)
    (hQ : ∀ ω, GoodPrimitives N.parameters N.primitives ω → ∀ x : S, QNEquations N x ω)
    (hF : ∀ ω, GoodPrimitives N.parameters N.primitives ω → ∀ x : S,
      FIFO N.parameters (networkPaths N x ω)) :
    Associated N (fifoModel N.parameters) := by
  refine ⟨rfl, ?_, ?_⟩
  · intro ω hg a x hadm
    have ha := hadm.1
    let f : ℕ → ℝ → (Fin K → ℝ) := fun n t k => (networkPaths N (x n) ω).T (a n * t) k / a n
    have hLip : ∀ n t s, 0 ≤ t → 0 ≤ s → ‖f n t - f n s‖ ≤ |t - s| := by
      intro n t s _ _
      refine (pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 (fun k => ?_)
      have han := ha n
      simp only [f, Pi.sub_apply, Real.norm_eq_abs]
      rw [← sub_div, abs_div, abs_of_pos han, div_le_iff₀ han]
      rcases le_total s t with hst | hst
      · have hl := T_lip N (x n) ω (a n * s) (a n * t) (mul_le_mul_of_nonneg_left hst han.le) k
        rw [abs_of_nonneg hl.1, abs_of_nonneg (by linarith)]; nlinarith [hl.2]
      · have hl := T_lip N (x n) ω (a n * t) (a n * s) (mul_le_mul_of_nonneg_left hst han.le) k
        rw [abs_sub_comm, abs_sub_comm t, abs_of_nonneg hl.1, abs_of_nonneg (by linarith)]
        nlinarith [hl.2]
    have h0 : ∀ n, ‖f n 0‖ ≤ 0 := by
      intro n
      have : f n 0 = 0 := by funext k; simp [f, T_zero]
      rw [this, norm_zero]
    obtain ⟨φ1, hφ1, g, -, hg1⟩ := aa_lemma 0 f hLip h0
    obtain ⟨B, hB⟩ := hadm.2.2.1
    have hB0 : 0 ≤ B := le_trans (div_nonneg (Nat.cast_nonneg _) (ha 0).le) (hB 0)
    let z : ℕ → Fin K → ℝ := fun n k =>
      (queueCount (N.coordinates (x (φ1 n))).val k : ℝ) / a (φ1 n)
    have hzmem : ∀ n, z n ∈ Metric.closedBall (0 : Fin K → ℝ) B := by
      intro n
      rw [Metric.mem_closedBall, dist_zero_right]
      refine (pi_norm_le_iff_of_nonneg hB0).2 (fun k => ?_)
      have han := ha (φ1 n)
      simp only [z, Real.norm_eq_abs]
      rw [abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) han.le)]
      refine le_trans ?_ (hB (φ1 n))
      refine div_le_div_of_nonneg_right ?_ han.le
      exact_mod_cast List.length_filter_le _ _
    obtain ⟨zb, -, φ2, hφ2, hz⟩ := tendsto_subseq_of_bounded Metric.isBounded_closedBall hzmem
    refine ⟨φ1 ∘ φ2, hφ1.comp hφ2, mkL N.parameters g zb, ?_⟩
    have hadm' := adm_comp N hadm (hφ1.comp hφ2)
    have hT : ∀ k, UC (fun n t => (networkPaths N ((x ∘ (φ1 ∘ φ2)) n) ω).T
        ((a ∘ (φ1 ∘ φ2)) n * t) k / (a ∘ (φ1 ∘ φ2)) n) (fun t => g t k) := by
      intro k R hR ε hε
      have := hφ2.tendsto_atTop.eventually (hg1 R hR ε hε)
      filter_upwards [this] with n hn t ht
      have h1 := hn t ht
      have h2 := norm_le_pi_norm (f (φ1 (φ2 n)) t - g t) k
      simp only [Pi.sub_apply, Real.norm_eq_abs] at h2
      exact lt_of_le_of_lt h2 h1
    have hz' : ∀ k, Tendsto (fun n => (queueCount (N.coordinates ((x ∘ (φ1 ∘ φ2)) n)).val k : ℝ) /
        (a ∘ (φ1 ∘ φ2)) n) atTop (𝓝 (zb k)) := by
      intro k
      exact ((continuous_apply k).tendsto zb).comp hz
    have hS := main_conv N ω hg (hQ ω hg) (a ∘ (φ1 ∘ φ2)) (x ∘ (φ1 ∘ φ2)) hadm' g zb hT hz'
    exact ⟨hS, mkL_sol N ω hg (hQ ω hg) _ _ hadm' (hF ω hg) g zb hS⟩
  · rintro L ⟨ω, hg, a, x, hadm, hS⟩
    exact main_sol N ω hg (hQ ω hg) a x hadm (hF ω hg) L hS

end BQ4_FL

open BramsonQueueing.FIFOKelly in
theorem solution {K J : ℕ} {S Ω : Type} [MetricSpace S]
    [MeasurableSpace S] [BorelSpace S] [LocallyCompactSpace S]
    [TopologicalSpace.SeparableSpace S] [MeasurableSpace Ω] (N : HLNetwork K J S Ω)
    (hQ : ∀ ω, GoodPrimitives N.parameters N.primitives ω → ∀ x : S, QNEquations N x ω)
    (hF : ∀ ω, GoodPrimitives N.parameters N.primitives ω → ∀ x : S,
      FIFO N.parameters (networkPaths N x ω)) :
    Associated N (fifoModel N.parameters) :=
  BQ4_FL.fifo_associated_main N hQ hF
