-- Prove2me | solution 1 for GeneralQPA.corollary_S4_23
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T23:19:28.905635+00:00
-- url     : https://prove2.me/submissions/21fdd66d-14fc-4179-85ef-708191048e12

import Mathlib
import Definitions.hex_3b.hex_f3.Def_GeneralQPA_Rates
import Definitions.hex_a6.hex_93.Def_GeneralQPA_Tableaux
import Theorems.hex_f8.hex_12.Thm_GeneralQPA_lemma_S4_21

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

open GeneralQPA
open scoped BigOperators
open Finset Filter Topology

attribute [local instance] Classical.propDecidable

namespace S422

lemma rising_succ (x : ℝ) (n : ℕ) : rising x (n + 1) = rising x n * (x + n) := by
  unfold rising; rw [ascPochhammer_succ_eval]

lemma rising_zero (x : ℝ) : rising x 0 = 1 := by unfold rising; simp

lemma rising_pos (x : ℝ) (hx : 0 < x) (n : ℕ) : 0 < rising x n := by
  induction n with
  | zero => rw [rising_zero]; exact one_pos
  | succ n ih => rw [rising_succ]; exact mul_pos ih (by positivity)

lemma fact_rising (n k : ℕ) : (Nat.factorial n : ℝ) * rising ((n : ℝ) + 1) k = (Nat.factorial (n + k) : ℝ) := by
  induction k with
  | zero => simp [rising_zero]
  | succ k ih =>
    rw [rising_succ, ← mul_assoc, ih, ← add_assoc, Nat.factorial_succ]
    push_cast; ring

lemma rising_abs_le (t m : ℕ) : |rising (-(t : ℝ)) m| ≤ rising ((t : ℝ) + 1) m := by
  induction m with
  | zero => simp [rising_zero]
  | succ m ih =>
    rw [rising_succ, rising_succ, abs_mul]
    apply mul_le_mul ih _ (abs_nonneg _) (le_of_lt (rising_pos _ (by positivity) _))
    rw [abs_le]; constructor <;> linarith [(Nat.cast_nonneg t : (0:ℝ) ≤ t), (Nat.cast_nonneg m : (0:ℝ) ≤ m)]

lemma rising_abs_ge (x : ℝ) (m : ℕ) (hx : x ≤ -(m : ℝ)) : (Nat.factorial m : ℝ) ≤ |rising x m| := by
  have key : ∀ j, j ≤ m → (∏ r ∈ range j, ((m : ℝ) - r)) ≤ |rising x j| := by
    intro j
    induction j with
    | zero => intro _; simp [rising_zero]
    | succ j ih =>
      intro hj
      rw [prod_range_succ, rising_succ, abs_mul]
      have h1 : (0 : ℝ) ≤ ∏ r ∈ range j, ((m : ℝ) - r) := by
        apply prod_nonneg; intro r hr; rw [mem_range] at hr
        have : (r : ℝ) ≤ m := by exact_mod_cast (by omega : r ≤ m)
        linarith
      have h2 : (m : ℝ) - j ≤ |x + j| := by
        have : (j : ℝ) + 1 ≤ m := by exact_mod_cast hj
        rw [abs_of_neg (by linarith)]; linarith
      have h3 : (0 : ℝ) ≤ (m : ℝ) - j := by
        have : (j : ℝ) + 1 ≤ m := by exact_mod_cast hj
        linarith
      exact mul_le_mul (ih (by omega)) h2 h3 (abs_nonneg _)
  have e : (∏ r ∈ range m, ((m : ℝ) - r)) = (Nat.factorial m : ℝ) := by
    rw [← Finset.prod_range_reflect]
    have : ∀ r ∈ range m, ((m : ℝ) - ((m - 1 - r : ℕ) : ℝ)) = ((r + 1 : ℕ) : ℝ) := by
      intro r hr; rw [mem_range] at hr
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
    rw [prod_congr rfl this, ← Nat.cast_prod, Finset.prod_range_add_one_eq_factorial]
  rw [← e]; exact key m le_rfl

lemma gEnt_scale (n : ℝ) (hn : 0 < n) (x : ℝ) (hx : 0 ≤ x) :
    gEnt (n * x) = n * gEnt x + n * x * Real.log n := by
  unfold gEnt
  rcases hx.eq_or_lt with h | h
  · subst h; simp
  · rw [Real.log_mul hn.ne' h.ne']; ring

lemma gEnt_shift (y t : ℝ) (hy : 0 ≤ y) (ht : 0 ≤ t) :
    gEnt (y + t) ≤ gEnt y + t + t * Real.log (y + t + 1) := by
  unfold gEnt
  rcases ht.eq_or_lt with h0 | htp
  · subst h0; simp
  have hyt : 0 < y + t := by linarith
  have hlog1 : Real.log (y + t) ≤ Real.log (y + t + 1) := Real.log_le_log hyt (by linarith)
  rcases hy.eq_or_lt with hy0 | hyp
  · subst hy0
    simp only [zero_add, zero_mul] at hlog1 ⊢
    nlinarith [mul_le_mul_of_nonneg_left hlog1 htp.le]
  · have h1 : Real.log (y + t) - Real.log y ≤ t / y := by
      rw [← Real.log_div hyt.ne' hyp.ne']
      have := Real.log_le_sub_one_of_pos (div_pos hyt hyp)
      have e : (y + t) / y - 1 = t / y := by field_simp; ring
      linarith
    have h2 : y * (Real.log (y + t) - Real.log y) ≤ t := by
      have := mul_le_mul_of_nonneg_left h1 hyp.le
      rwa [mul_div_cancel₀ _ hyp.ne'] at this
    nlinarith [mul_le_mul_of_nonneg_left hlog1 htp.le]

lemma log_div_tendsto (y : ℕ → ℝ) (hy : ∀ n, 0 ≤ y n) (L : ℝ)
    (hL : Tendsto (fun n : ℕ => y n / n) atTop (𝓝 L)) :
    Tendsto (fun n : ℕ => Real.log (y n + 1) / n) atTop (𝓝 0) := by
  have hev : ∀ᶠ n : ℕ in atTop, y n / n < |L| + 1 :=
    hL (Iio_mem_nhds (by linarith [le_abs_self L]))
  have hlog : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
    have := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
    simpa using this
  set C : ℝ := |L| + 2 with hC
  have hC1 : 1 < C := by rw [hC]; linarith [abs_nonneg L]
  have hup : Tendsto (fun n : ℕ => (Real.log C + Real.log n) / n) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => Real.log C / n) atTop (𝓝 0) :=
      tendsto_const_div_atTop_nhds_zero_nat _
    have h2 : Tendsto (fun n : ℕ => Real.log n / n) atTop (𝓝 0) :=
      hlog.comp tendsto_natCast_atTop_atTop
    have := h1.add h2
    simp only [add_zero] at this
    refine this.congr (fun n => ?_)
    simp only [Function.comp, add_div]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    apply div_nonneg (Real.log_nonneg (by linarith [hy n])) hn0.le
  · filter_upwards [hev, eventually_ge_atTop 1] with n h hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have h1 : y n < (|L| + 1) * n := by rwa [div_lt_iff₀ hn0] at h
    have h2 : y n + 1 ≤ C * n := by
      rw [hC]; have : (1 : ℝ) ≤ n := by exact_mod_cast hn
      nlinarith
    apply div_le_div_of_nonneg_right _ hn0.le
    rw [← Real.log_mul (by linarith) hn0.ne']
    exact Real.log_le_log (by linarith [hy n]) h2

end S422

namespace S422

variable {d : ℕ}

/-- the shifted gap below `k`, as a natural number -/
def Dn (ς : YD d) (k ℓ : Fin d) : ℕ := (shiftedGap ς k ℓ).toNat

/-- the positive upper bound -/
noncomputable def Ub (ς : YD d) (k : Fin d) (mv : Fin d → ℕ) (tt : ℕ → ℕ) : ℝ :=
  (Nat.multinomial univ mv : ℝ) * (∏ ℓ ∈ univ.filter (· < k), (2 : ℝ) ^ (tt ℓ.val + mv ℓ)) *
    ∏ ℓ ∈ univ.filter (k < ·), ((Nat.factorial (tt (ℓ.val - 1) + mv ℓ) : ℝ) /
      (Nat.factorial (tt (ℓ.val - 1)) : ℝ) *
      ((Nat.factorial (Dn ς k ℓ) : ℝ) / (Nat.factorial (Dn ς k ℓ + mv ℓ) : ℝ)))

lemma Ub_pos (ς : YD d) (k : Fin d) (mv : Fin d → ℕ) (tt : ℕ → ℕ) : 0 < Ub ς k mv tt := by
  unfold Ub
  apply mul_pos (mul_pos _ (prod_pos (fun _ _ => by positivity))) (prod_pos (fun _ _ => by positivity))
  exact_mod_cast Nat.multinomial_pos _ _

lemma num_le_Ub (n : ℕ) (ς : YD d) (hς : ς ∈ partitionsOf d n) (k : Fin d) (mv : Fin d → ℕ)
    (hmv : ∀ (i : Fin d) (h : i.val + 1 < d), (mv i : ℤ) ≤ ς i - ς (nextRow i h)) (tt : ℕ → ℕ) :
    intensiveNumerator ς k mv tt ≤ Ub ς k mv tt := by
  have hanti : Antitone ς := (Finset.mem_filter.mp hς).2.1
  unfold intensiveNumerator Ub
  set A := ∏ ℓ ∈ univ.filter (· < k),
      rising (-(tt ℓ.val : ℝ)) (mv ℓ) / rising ((shiftedGap ς k ℓ : ℝ) + 1) (mv ℓ) with hA
  set B := ∏ ℓ ∈ univ.filter (k < ·),
      rising ((tt (ℓ.val - 1) : ℝ) + 1) (mv ℓ) / rising ((shiftedGap ς k ℓ : ℝ) + 1) (mv ℓ) with hB
  have hBeq : B = ∏ ℓ ∈ univ.filter (k < ·), ((Nat.factorial (tt (ℓ.val - 1) + mv ℓ) : ℝ) /
      (Nat.factorial (tt (ℓ.val - 1)) : ℝ) *
      ((Nat.factorial (Dn ς k ℓ) : ℝ) / (Nat.factorial (Dn ς k ℓ + mv ℓ) : ℝ))) := by
    rw [hB]
    apply prod_congr rfl
    intro ℓ hℓ
    simp only [mem_filter, mem_univ, true_and] at hℓ
    have hnn : 0 ≤ shiftedGap ς k ℓ := by
      unfold shiftedGap
      have := hanti hℓ.le
      simp only [Fin.lt_iff_val_lt_val] at hℓ
      omega
    have hD : ((shiftedGap ς k ℓ : ℤ) : ℝ) = ((Dn ς k ℓ : ℕ) : ℝ) := by
      unfold Dn
      have : ((shiftedGap ς k ℓ).toNat : ℤ) = shiftedGap ς k ℓ := Int.toNat_of_nonneg hnn
      rw [← this]; push_cast; rfl
    rw [hD]
    have h1 := fact_rising (tt (ℓ.val - 1)) (mv ℓ)
    have h2 := fact_rising (Dn ς k ℓ) (mv ℓ)
    have hf1 : (0 : ℝ) < Nat.factorial (tt (ℓ.val - 1)) := by exact_mod_cast Nat.factorial_pos _
    have hf2 : (0 : ℝ) < Nat.factorial (Dn ς k ℓ) := by exact_mod_cast Nat.factorial_pos _
    have hf3 : (0 : ℝ) < Nat.factorial (Dn ς k ℓ + mv ℓ) := by exact_mod_cast Nat.factorial_pos _
    rw [← h1, ← h2]
    have hr1 := rising_pos ((Dn ς k ℓ : ℝ) + 1) (by positivity) (mv ℓ)
    field_simp
  have hB0 : 0 ≤ B := by rw [hBeq]; exact prod_nonneg (fun _ _ => by positivity)
  have hAabs : |A| ≤ ∏ ℓ ∈ univ.filter (· < k), (2 : ℝ) ^ (tt ℓ.val + mv ℓ) := by
    rw [hA, Finset.abs_prod]
    apply prod_le_prod (fun _ _ => abs_nonneg _)
    intro ℓ hℓ
    simp only [mem_filter, mem_univ, true_and] at hℓ
    have hl1 : ℓ.val + 1 < d := by have := k.isLt; simp only [Fin.lt_iff_val_lt_val] at hℓ; omega
    have hm := hmv ℓ hl1
    have h2 : ς k ≤ ς (nextRow ℓ hl1) := hanti (by
      simp only [nextRow, Fin.le_iff_val_le_val]; simp only [Fin.lt_iff_val_lt_val] at hℓ; omega)
    have hx : ((shiftedGap ς k ℓ : ℤ) : ℝ) + 1 ≤ -((mv ℓ : ℕ) : ℝ) := by
      have : shiftedGap ς k ℓ + 1 ≤ -((mv ℓ : ℕ) : ℤ) := by
        unfold shiftedGap; simp only [Fin.lt_iff_val_lt_val] at hℓ; omega
      exact_mod_cast this
    have hge := rising_abs_ge _ (mv ℓ) hx
    have hfp : (0 : ℝ) < Nat.factorial (mv ℓ) := by exact_mod_cast Nat.factorial_pos _
    rw [abs_div]
    calc |rising (-(tt ℓ.val : ℝ)) (mv ℓ)| / |rising ((shiftedGap ς k ℓ : ℝ) + 1) (mv ℓ)|
        ≤ rising ((tt ℓ.val : ℝ) + 1) (mv ℓ) / (Nat.factorial (mv ℓ) : ℝ) :=
          div_le_div₀ (le_of_lt (rising_pos _ (by positivity) _)) (rising_abs_le _ _) hfp hge
      _ = ((tt ℓ.val + mv ℓ).choose (mv ℓ) : ℝ) := by
          have h1 := fact_rising (tt ℓ.val) (mv ℓ)
          have hc := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left (mv ℓ) (tt ℓ.val))
          rw [show tt ℓ.val + mv ℓ - mv ℓ = tt ℓ.val by omega] at hc
          have hc' : ((tt ℓ.val + mv ℓ).choose (mv ℓ) : ℝ) * (Nat.factorial (mv ℓ) : ℝ) *
              (Nat.factorial (tt ℓ.val) : ℝ) = (Nat.factorial (tt ℓ.val + mv ℓ) : ℝ) := by
            exact_mod_cast hc
          have hft : (0 : ℝ) < Nat.factorial (tt ℓ.val) := by exact_mod_cast Nat.factorial_pos _
          rw [div_eq_iff hfp.ne']
          apply mul_left_cancel₀ hft.ne'
          rw [h1, ← hc']; ring
      _ ≤ (2 : ℝ) ^ (tt ℓ.val + mv ℓ) := by exact_mod_cast Nat.choose_le_two_pow _ _
  have hmult : (0 : ℝ) ≤ (Nat.multinomial univ mv : ℝ) := Nat.cast_nonneg _
  calc (Nat.multinomial univ mv : ℝ) * A * B ≤ (Nat.multinomial univ mv : ℝ) * |A| * B := by
        apply mul_le_mul_of_nonneg_right _ hB0
        exact mul_le_mul_of_nonneg_left (le_abs_self A) hmult
    _ ≤ (Nat.multinomial univ mv : ℝ) * (∏ ℓ ∈ univ.filter (· < k), (2 : ℝ) ^ (tt ℓ.val + mv ℓ)) * B := by
        apply mul_le_mul_of_nonneg_right _ hB0
        exact mul_le_mul_of_nonneg_left hAabs hmult
    _ = _ := by rw [hBeq]

end S422

namespace S422

variable {d : ℕ}

lemma scale_nat (n : ℝ) (hn : 0 < n) (y : ℝ) (hy : 0 ≤ y) :
    gEnt y = n * gEnt (y / n) + y * Real.log n := by
  have := gEnt_scale n hn (y / n) (div_nonneg hy hn.le)
  rw [mul_div_cancel₀ _ hn.ne'] at this
  rw [this]

section
variable (K : ℝ) (hK : ∀ y : ℕ, |Real.log (Nat.factorial y : ℝ) - (gEnt y - y)| ≤ K * Real.log ((y : ℝ) + 1))
include hK

lemma stir_up (y : ℕ) : Real.log (Nat.factorial y : ℝ) ≤ gEnt y - y + K * Real.log ((y : ℝ) + 1) := by
  have := hK y; rw [abs_le] at this; linarith [this.2]

lemma stir_lo (y : ℕ) : gEnt y - y - K * Real.log ((y : ℝ) + 1) ≤ Real.log (Nat.factorial y : ℝ) := by
  have := hK y; rw [abs_le] at this; linarith [this.1]

lemma T3_term (n : ℝ) (hn : 0 < n) (t m D : ℕ) :
    Real.log (Nat.factorial (t + m) : ℝ) - Real.log (Nat.factorial t : ℝ) +
        Real.log (Nat.factorial D : ℝ) - Real.log (Nat.factorial (D + m) : ℝ) ≤
      n * (gEnt ((m : ℝ) / n) + gEnt ((D : ℝ) / n) - gEnt (((D : ℝ) + m) / n)) +
        K * (Real.log ((t : ℝ) + m + 1) + Real.log ((D : ℝ) + 1) + Real.log ((D : ℝ) + m + 1)) +
        t * Real.log ((m : ℝ) + t + 1) := by
  have h1 := stir_up K hK (t + m)
  have h2 : 0 ≤ Real.log (Nat.factorial t : ℝ) :=
    Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero t))
  have h3 := stir_up K hK D
  have h4 := stir_lo K hK (D + m)
  have hsh := gEnt_shift (m : ℝ) (t : ℝ) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have e1 := scale_nat n hn (m : ℝ) (Nat.cast_nonneg _)
  have e2 := scale_nat n hn (D : ℝ) (Nat.cast_nonneg _)
  have e3 := scale_nat n hn ((D : ℝ) + m) (by positivity)
  push_cast at h1 h4
  have e4 : ((t : ℝ) + m) = (m : ℝ) + t := by ring
  rw [e4] at h1
  have e5 : (m : ℝ) + t + 1 = (t : ℝ) + m + 1 := by ring
  rw [e5] at hsh ⊢
  have e6 : ((D : ℝ) + m) / n = (D : ℝ) / n + (m : ℝ) / n := by ring
  rw [show (m : ℝ) + t + 1 = (t : ℝ) + m + 1 by ring] at h1
  nlinarith [e1, e2, e3]

lemma T1_bound (n : ℝ) (hn : 0 < n) (mv : Fin d → ℕ) :
    Real.log (Nat.multinomial univ mv : ℝ) ≤
      n * (gEnt ((∑ ℓ, (mv ℓ : ℝ)) / n) - ∑ ℓ, gEnt ((mv ℓ : ℝ) / n)) +
        K * (Real.log ((∑ ℓ, (mv ℓ : ℝ)) + 1) + ∑ ℓ, Real.log ((mv ℓ : ℝ) + 1)) := by
  have hspec := Nat.multinomial_spec univ mv
  have hspecR : (∏ i, (Nat.factorial (mv i) : ℝ)) * (Nat.multinomial univ mv : ℝ) =
      (Nat.factorial (∑ i, mv i) : ℝ) := by exact_mod_cast hspec
  have hpos : ∀ i, (0 : ℝ) < Nat.factorial (mv i) := fun i => by exact_mod_cast Nat.factorial_pos _
  have hmpos : (0 : ℝ) < Nat.multinomial univ mv := by exact_mod_cast Nat.multinomial_pos _ _
  have hlog : ∑ i, Real.log (Nat.factorial (mv i) : ℝ) + Real.log (Nat.multinomial univ mv : ℝ) =
      Real.log (Nat.factorial (∑ i, mv i) : ℝ) := by
    rw [← hspecR, Real.log_mul (prod_pos (fun i _ => hpos i)).ne' hmpos.ne',
      Real.log_prod (fun i _ => (hpos i).ne')]
  have hM := stir_up K hK (∑ i, mv i)
  have hmi : ∀ i, gEnt (mv i : ℝ) - mv i - K * Real.log ((mv i : ℝ) + 1) ≤
      Real.log (Nat.factorial (mv i) : ℝ) := fun i => stir_lo K hK (mv i)
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ univ) => hmi i)
  push_cast at hM
  have eM := scale_nat n hn (∑ ℓ, (mv ℓ : ℝ)) (sum_nonneg (fun _ _ => Nat.cast_nonneg _))
  have ei : ∀ i, gEnt (mv i : ℝ) = n * gEnt ((mv i : ℝ) / n) + (mv i : ℝ) * Real.log n :=
    fun i => scale_nat n hn (mv i : ℝ) (Nat.cast_nonneg _)
  simp only [ei, sum_sub_distrib, sum_add_distrib, ← mul_sum, ← sum_mul] at hsum
  rw [Finset.mul_sum] at *
  have : Real.log (Nat.multinomial univ mv : ℝ) = Real.log (Nat.factorial (∑ i, mv i) : ℝ) -
      ∑ i, Real.log (Nat.factorial (mv i) : ℝ) := by linarith
  rw [this]
  rw [mul_sub, mul_add, Finset.mul_sum]
  nlinarith [hsum, hM, eM]

end

end S422

namespace S422

variable {d : ℕ}

noncomputable def Fx (n : ℕ) (ς : YD d) (k : Fin d) (mv : Fin d → ℕ) : ℝ :=
  (gEnt ((∑ ℓ, (mv ℓ : ℝ)) / n) - ∑ ℓ, gEnt ((mv ℓ : ℝ) / n)) +
    ∑ ℓ ∈ univ.filter (k < ·), (gEnt ((mv ℓ : ℝ) / n) + gEnt ((Dn ς k ℓ : ℝ) / n) -
      gEnt (((Dn ς k ℓ : ℝ) + mv ℓ) / n))

noncomputable def Ex (K : ℝ) (ς : YD d) (k : Fin d) (mv : Fin d → ℕ) (tt : ℕ → ℕ) : ℝ :=
  K * (Real.log ((∑ ℓ, (mv ℓ : ℝ)) + 1) + ∑ ℓ, Real.log ((mv ℓ : ℝ) + 1)) +
    ∑ ℓ ∈ univ.filter (· < k), (((tt ℓ.val : ℝ) + mv ℓ) * Real.log 2) +
    ∑ ℓ ∈ univ.filter (k < ·), (K * (Real.log ((tt (ℓ.val - 1) : ℝ) + mv ℓ + 1) +
      Real.log ((Dn ς k ℓ : ℝ) + 1) + Real.log ((Dn ς k ℓ : ℝ) + mv ℓ + 1)) +
      (tt (ℓ.val - 1) : ℝ) * Real.log ((mv ℓ : ℝ) + tt (ℓ.val - 1) + 1))

lemma logUb_le (K : ℝ)
    (hK : ∀ y : ℕ, |Real.log (Nat.factorial y : ℝ) - (gEnt y - y)| ≤ K * Real.log ((y : ℝ) + 1))
    (n : ℕ) (hn : 1 ≤ n) (ς : YD d) (k : Fin d) (mv : Fin d → ℕ) (tt : ℕ → ℕ) :
    Real.log (Ub ς k mv tt) ≤ n * Fx n ς k mv + Ex K ς k mv tt := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hmpos : (0 : ℝ) < Nat.multinomial univ mv := by exact_mod_cast Nat.multinomial_pos _ _
  have hP1 : ∀ ℓ ∈ univ.filter (· < k), (0 : ℝ) < (2 : ℝ) ^ (tt ℓ.val + mv ℓ) := fun _ _ => by positivity
  have hP2 : ∀ ℓ ∈ univ.filter (k < ·), (0 : ℝ) < (Nat.factorial (tt (ℓ.val - 1) + mv ℓ) : ℝ) /
      (Nat.factorial (tt (ℓ.val - 1)) : ℝ) *
      ((Nat.factorial (Dn ς k ℓ) : ℝ) / (Nat.factorial (Dn ς k ℓ + mv ℓ) : ℝ)) := fun _ _ => by positivity
  unfold Ub
  rw [Real.log_mul (mul_pos hmpos (prod_pos hP1)).ne' (prod_pos hP2).ne',
    Real.log_mul hmpos.ne' (prod_pos hP1).ne', Real.log_prod (fun ℓ h => (hP1 ℓ h).ne'),
    Real.log_prod (fun ℓ h => (hP2 ℓ h).ne')]
  have h1 := T1_bound K hK (n : ℝ) hn0 mv
  have h2 : ∀ ℓ ∈ univ.filter (· < k), Real.log ((2 : ℝ) ^ (tt ℓ.val + mv ℓ)) =
      ((tt ℓ.val : ℝ) + mv ℓ) * Real.log 2 := by
    intro ℓ _; rw [Real.log_pow]; push_cast; ring
  have h3 : ∀ ℓ ∈ univ.filter (k < ·), Real.log ((Nat.factorial (tt (ℓ.val - 1) + mv ℓ) : ℝ) /
      (Nat.factorial (tt (ℓ.val - 1)) : ℝ) *
      ((Nat.factorial (Dn ς k ℓ) : ℝ) / (Nat.factorial (Dn ς k ℓ + mv ℓ) : ℝ))) ≤
      n * (gEnt ((mv ℓ : ℝ) / n) + gEnt ((Dn ς k ℓ : ℝ) / n) - gEnt (((Dn ς k ℓ : ℝ) + mv ℓ) / n)) +
      (K * (Real.log ((tt (ℓ.val - 1) : ℝ) + mv ℓ + 1) +
        Real.log ((Dn ς k ℓ : ℝ) + 1) + Real.log ((Dn ς k ℓ : ℝ) + mv ℓ + 1)) +
        (tt (ℓ.val - 1) : ℝ) * Real.log ((mv ℓ : ℝ) + tt (ℓ.val - 1) + 1)) := by
    intro ℓ _
    have hf : ∀ y : ℕ, (0 : ℝ) < Nat.factorial y := fun y => by exact_mod_cast Nat.factorial_pos _
    rw [Real.log_mul (div_pos (hf _) (hf _)).ne' (div_pos (hf _) (hf _)).ne',
      Real.log_div (hf _).ne' (hf _).ne', Real.log_div (hf _).ne' (hf _).ne']
    have := T3_term K hK (n : ℝ) hn0 (tt (ℓ.val - 1)) (mv ℓ) (Dn ς k ℓ)
    linarith
  rw [sum_congr rfl h2]
  have h3' := sum_le_sum h3
  rw [sum_add_distrib, ← mul_sum] at h3'
  unfold Fx Ex
  rw [mul_add]
  linarith

end S422

open S422 in
theorem S422_main {d : ℕ} (k : Fin d) (Rinf δ : Fin d → ℝ) (hR0 : ∀ ℓ, 0 ≤ Rinf ℓ)
    (hRk : ∀ ℓ, ℓ < k → Rinf ℓ = 0) (hδ : ∀ ℓ, k < ℓ → 0 < δ ℓ)
    (ς : ℕ → YD d) (hς : ∀ n, ς n ∈ partitionsOf d n) (mv : ℕ → Fin d → ℕ)
    (hmv : ∀ n (i : Fin d) (h : i.val + 1 < d), (mv n i : ℤ) ≤ ς n i - ς n (nextRow i h))
    (hmlim : ∀ ℓ, Tendsto (fun n : ℕ => (mv n ℓ : ℝ) / n) atTop (𝓝 (Rinf ℓ)))
    (hΔlim : ∀ ℓ, k < ℓ → Tendsto (fun n : ℕ => ((ς n k - ς n ℓ : ℤ) : ℝ) / n) atTop (𝓝 (δ ℓ)))
    (tt : ℕ → ℕ) :
    ∃ η : ℕ → ℝ, Tendsto η atTop (𝓝 0) ∧ ∀ᶠ n in atTop,
      intensiveNumerator (ς n) k (mv n) tt ≤
        Real.exp ((n : ℝ) * phiRate k Rinf δ + (n : ℝ) * η n) := by
  obtain ⟨K, hK⟩ := lemma_S4_21
  set Φ := phiRate k Rinf δ with hΦ
  refine ⟨fun n => (Fx n (ς n) k (mv n) - Φ) + Ex K (ς n) k (mv n) tt / n, ?_, ?_⟩
  · -- convergence
    have hinv : Tendsto (fun n : ℕ => (1 : ℝ) / n) atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat 1
    have hconst : ∀ c : ℝ, Tendsto (fun n : ℕ => c / n) atTop (𝓝 0) :=
      fun c => tendsto_const_div_atTop_nhds_zero_nat c
    have hg : Continuous gEnt := by
      have : gEnt = fun x => x * Real.log x := by funext x; rfl
      rw [this]; exact Real.continuous_mul_log
    -- D / n → δ for rows below k
    have hDn : ∀ n : ℕ, ∀ ℓ : Fin d, k < ℓ → ((Dn (ς n) k ℓ : ℕ) : ℝ) =
        ((ς n k - ς n ℓ : ℤ) : ℝ) + (((ℓ : ℕ) : ℝ) - ((k : ℕ) : ℝ)) := by
      intro n ℓ hℓ
      have hanti : Antitone (ς n) := (Finset.mem_filter.mp (hς n)).2.1
      have hnn : 0 ≤ shiftedGap (ς n) k ℓ := by
        unfold shiftedGap
        have := hanti hℓ.le
        simp only [Fin.lt_iff_val_lt_val] at hℓ
        omega
      unfold Dn
      have : ((shiftedGap (ς n) k ℓ).toNat : ℤ) = shiftedGap (ς n) k ℓ := Int.toNat_of_nonneg hnn
      have h2 : (((shiftedGap (ς n) k ℓ).toNat : ℕ) : ℝ) = (((shiftedGap (ς n) k ℓ).toNat : ℤ) : ℝ) := by
        push_cast; rfl
      rw [h2, this]; unfold shiftedGap; push_cast; ring
    have hDlim : ∀ ℓ : Fin d, k < ℓ →
        Tendsto (fun n : ℕ => ((Dn (ς n) k ℓ : ℕ) : ℝ) / n) atTop (𝓝 (δ ℓ)) := by
      intro ℓ hℓ
      have := (hΔlim ℓ hℓ).add (hconst (((ℓ : ℕ) : ℝ) - ((k : ℕ) : ℝ)))
      rw [add_zero] at this
      refine this.congr (fun n => ?_)
      rw [hDn n ℓ hℓ, add_div]
    have hMlim : Tendsto (fun n : ℕ => (∑ ℓ, (mv n ℓ : ℝ)) / n) atTop (𝓝 (∑ ℓ, Rinf ℓ)) := by
      have := tendsto_finset_sum (univ : Finset (Fin d)) (fun ℓ _ => hmlim ℓ)
      refine this.congr (fun n => ?_)
      rw [Finset.sum_div]
    -- Fx → Φ
    have hF : Tendsto (fun n : ℕ => Fx n (ς n) k (mv n)) atTop (𝓝 Φ) := by
      have h1 : Tendsto (fun n : ℕ => (gEnt ((∑ ℓ, (mv n ℓ : ℝ)) / n) - ∑ ℓ, gEnt ((mv n ℓ : ℝ) / n)) +
          ∑ ℓ ∈ univ.filter (k < ·), (gEnt ((mv n ℓ : ℝ) / n) + gEnt ((Dn (ς n) k ℓ : ℝ) / n) -
            gEnt (((Dn (ς n) k ℓ : ℝ) + mv n ℓ) / n))) atTop
          (𝓝 ((gEnt (∑ ℓ, Rinf ℓ) - ∑ ℓ, gEnt (Rinf ℓ)) +
            ∑ ℓ ∈ univ.filter (k < ·), (gEnt (Rinf ℓ) + gEnt (δ ℓ) - gEnt (δ ℓ + Rinf ℓ)))) := by
        apply Tendsto.add
        · apply Tendsto.sub
          · exact (hg.tendsto _).comp hMlim
          · exact tendsto_finset_sum _ (fun ℓ _ => (hg.tendsto _).comp (hmlim ℓ))
        · apply tendsto_finset_sum
          intro ℓ hℓ
          simp only [mem_filter, mem_univ, true_and] at hℓ
          apply Tendsto.sub
          · exact ((hg.tendsto _).comp (hmlim ℓ)).add ((hg.tendsto _).comp (hDlim ℓ hℓ))
          · have := (hDlim ℓ hℓ).add (hmlim ℓ)
            refine ((hg.tendsto _).comp this).congr (fun n => ?_)
            simp only [Function.comp, add_div]
      have hval : (gEnt (∑ ℓ, Rinf ℓ) - ∑ ℓ, gEnt (Rinf ℓ)) +
          ∑ ℓ ∈ univ.filter (k < ·), (gEnt (Rinf ℓ) + gEnt (δ ℓ) - gEnt (δ ℓ + Rinf ℓ)) = Φ := by
        rw [hΦ]
        unfold phiRate
        have hsplit : ∑ ℓ, gEnt (Rinf ℓ) =
            (∑ ℓ ∈ univ.filter (· < k), gEnt (Rinf ℓ)) + gEnt (Rinf k) +
              ∑ ℓ ∈ univ.filter (k < ·), gEnt (Rinf ℓ) := by
          rw [← sum_filter_add_sum_filter_not univ (· < k)]
          have : univ.filter (fun j => ¬ j < k) = insert k (univ.filter (k < ·)) := by
            ext j
            simp only [mem_filter, mem_univ, true_and, mem_insert, not_lt, Fin.le_iff_val_le_val,
              Fin.lt_iff_val_lt_val, Fin.ext_iff]
            omega
          rw [this, sum_insert (by simp)]
          ring
        have hzero : ∑ ℓ ∈ univ.filter (· < k), gEnt (Rinf ℓ) = 0 := by
          apply sum_eq_zero
          intro ℓ hℓ
          simp only [mem_filter, mem_univ, true_and] at hℓ
          rw [hRk ℓ hℓ]; simp [gEnt]
        rw [hsplit, hzero]
        simp only [sum_sub_distrib, sum_add_distrib]
        ring
      rw [← hval]
      exact h1.congr (fun n => rfl)
    -- Ex / n → 0
    have hE : Tendsto (fun n : ℕ => Ex K (ς n) k (mv n) tt / n) atTop (𝓝 0) := by
      have hL : ∀ (y : ℕ → ℝ), (∀ n, 0 ≤ y n) → ∀ L, Tendsto (fun n : ℕ => y n / n) atTop (𝓝 L) →
          Tendsto (fun n : ℕ => Real.log (y n + 1) / n) atTop (𝓝 0) := log_div_tendsto
      have hm'' : ∀ ℓ (c : ℕ), Tendsto (fun n : ℕ => ((c : ℝ) + mv n ℓ) / n) atTop (𝓝 (Rinf ℓ)) := by
        intro ℓ c
        have := (hconst (c : ℝ)).add (hmlim ℓ)
        rw [zero_add] at this
        refine this.congr (fun n => ?_)
        rw [add_div]
      have z1 : Tendsto (fun n : ℕ => K * (Real.log ((∑ ℓ, (mv n ℓ : ℝ)) + 1) / n +
          ∑ ℓ, Real.log ((mv n ℓ : ℝ) + 1) / n)) atTop (𝓝 0) := by
        have a1 := hL (fun n => ∑ ℓ, (mv n ℓ : ℝ)) (fun n => sum_nonneg (fun _ _ => Nat.cast_nonneg _)) _ hMlim
        have a2 : Tendsto (fun n : ℕ => ∑ ℓ, Real.log ((mv n ℓ : ℝ) + 1) / n) atTop (𝓝 0) := by
          have := tendsto_finset_sum (univ : Finset (Fin d))
            (fun ℓ _ => hL (fun n => (mv n ℓ : ℝ)) (fun n => Nat.cast_nonneg _) _ (hmlim ℓ))
          simpa using this
        have := (a1.add a2).const_mul K
        simpa using this
      have z2 : Tendsto (fun n : ℕ => ∑ ℓ ∈ univ.filter (· < k), (((tt ℓ.val : ℝ) + mv n ℓ) / n * Real.log 2))
          atTop (𝓝 0) := by
        have := tendsto_finset_sum (univ.filter (· < k)) (fun ℓ (hℓ : ℓ ∈ univ.filter (· < k)) =>
          (hm'' ℓ (tt ℓ.val)).mul_const (Real.log 2))
        have hz : ∑ ℓ ∈ univ.filter (· < k), Rinf ℓ * Real.log 2 = 0 := by
          apply sum_eq_zero; intro ℓ hℓ
          simp only [mem_filter, mem_univ, true_and] at hℓ
          rw [hRk ℓ hℓ, zero_mul]
        rw [hz] at this
        exact this
      have z3 : Tendsto (fun n : ℕ => ∑ ℓ ∈ univ.filter (k < ·),
          (K * (Real.log ((tt (ℓ.val - 1) : ℝ) + mv n ℓ + 1) / n +
            Real.log ((Dn (ς n) k ℓ : ℝ) + 1) / n + Real.log ((Dn (ς n) k ℓ : ℝ) + mv n ℓ + 1) / n) +
            (tt (ℓ.val - 1) : ℝ) * (Real.log ((mv n ℓ : ℝ) + tt (ℓ.val - 1) + 1) / n))) atTop (𝓝 0) := by
        have := tendsto_finset_sum (univ.filter (k < ·)) (fun ℓ (hℓ : ℓ ∈ univ.filter (k < ·)) => by
          simp only [mem_filter, mem_univ, true_and] at hℓ
          have b1 := hL (fun n => (tt (ℓ.val - 1) : ℝ) + mv n ℓ) (fun n => by positivity) _
            (hm'' ℓ (tt (ℓ.val - 1)))
          have b2 := hL (fun n => (Dn (ς n) k ℓ : ℝ)) (fun n => Nat.cast_nonneg _) _ (hDlim ℓ hℓ)
          have hDm : Tendsto (fun n : ℕ => ((Dn (ς n) k ℓ : ℝ) + mv n ℓ) / n) atTop
              (𝓝 (δ ℓ + Rinf ℓ)) := by
            have := (hDlim ℓ hℓ).add (hmlim ℓ)
            refine this.congr (fun n => ?_)
            rw [add_div]
          have b3 := hL (fun n => (Dn (ς n) k ℓ : ℝ) + mv n ℓ) (fun n => by positivity) _ hDm
          have hmt : Tendsto (fun n : ℕ => ((mv n ℓ : ℝ) + tt (ℓ.val - 1)) / n) atTop (𝓝 (Rinf ℓ)) := by
            refine (hm'' ℓ (tt (ℓ.val - 1))).congr (fun n => ?_)
            ring
          have b4 := hL (fun n => (mv n ℓ : ℝ) + tt (ℓ.val - 1)) (fun n => by positivity) _ hmt
          have := ((b1.add b2).add b3).const_mul K |>.add (b4.const_mul (tt (ℓ.val - 1) : ℝ))
          simp only [add_zero, mul_zero] at this
          exact this)
        simpa using this
      have z1' : Tendsto (fun n : ℕ => K * (Real.log ((∑ ℓ, (mv n ℓ : ℝ)) + 1) +
          ∑ ℓ, Real.log ((mv n ℓ : ℝ) + 1)) / n) atTop (𝓝 0) :=
        z1.congr (fun n => by rw [mul_div_assoc, add_div, sum_div])
      have z2' : Tendsto (fun n : ℕ => (∑ ℓ ∈ univ.filter (· < k),
          (((tt ℓ.val : ℝ) + mv n ℓ) * Real.log 2)) / n) atTop (𝓝 0) :=
        z2.congr (fun n => by rw [sum_div]; apply sum_congr rfl; intro ℓ _; ring)
      have z3' : Tendsto (fun n : ℕ => (∑ ℓ ∈ univ.filter (k < ·),
          (K * (Real.log ((tt (ℓ.val - 1) : ℝ) + mv n ℓ + 1) +
            Real.log ((Dn (ς n) k ℓ : ℝ) + 1) + Real.log ((Dn (ς n) k ℓ : ℝ) + mv n ℓ + 1)) +
            (tt (ℓ.val - 1) : ℝ) * Real.log ((mv n ℓ : ℝ) + tt (ℓ.val - 1) + 1))) / n) atTop (𝓝 0) :=
        z3.congr (fun n => by rw [sum_div]; apply sum_congr rfl; intro ℓ _; ring)
      have := (z1'.add z2').add z3'
      simp only [add_zero] at this
      refine this.congr (fun n => ?_)
      unfold Ex
      rw [add_div, add_div]
    have := (hF.sub (tendsto_const_nhds (x := Φ))).add hE
    simp only [sub_self, add_zero] at this
    exact this
  · -- the pointwise bound
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have h1 := num_le_Ub n (ς n) (hς n) k (mv n) (hmv n) tt
    have h2 := logUb_le K hK n hn (ς n) k (mv n) tt
    have hU := Ub_pos (ς n) k (mv n) tt
    calc intensiveNumerator (ς n) k (mv n) tt ≤ Ub (ς n) k (mv n) tt := h1
      _ = Real.exp (Real.log (Ub (ς n) k (mv n) tt)) := (Real.exp_log hU).symm
      _ ≤ Real.exp (n * Fx n (ς n) k (mv n) + Ex K (ς n) k (mv n) tt) := Real.exp_le_exp.mpr h2
      _ = Real.exp ((n : ℝ) * Φ + (n : ℝ) * ((Fx n (ς n) k (mv n) - Φ) + Ex K (ς n) k (mv n) tt / n)) := by
          congr 1; field_simp; ring

namespace S423

open S422

variable {d : ℕ}

lemma gEnt_cont : Continuous gEnt := by
  have : gEnt = fun x => x * Real.log x := by funext x; rfl
  rw [this]; exact Real.continuous_mul_log

lemma incr_strict (r : ℝ) (hr : 0 < r) :
    StrictMonoOn (fun a => gEnt (a + r) - gEnt a) (Set.Ici 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici 0)
  · exact ((gEnt_cont.comp (continuous_id.add continuous_const)).sub gEnt_cont).continuousOn
  · intro a ha
    rw [interior_Ici] at ha
    have ha0 : 0 < a := ha
    have hfun : (fun a => gEnt (a + r) - gEnt a) =
        (fun a => (a + r) * Real.log (a + r) - a * Real.log a) := by funext a; rfl
    rw [hfun]
    have h1 : HasDerivAt (fun a => (a + r) * Real.log (a + r)) (Real.log (a + r) + 1) a := by
      have h2 := (Real.hasDerivAt_mul_log (show a + r ≠ 0 by linarith)).comp a
        ((hasDerivAt_id a).add_const r)
      simp only [Function.comp, id, mul_one] at h2
      exact h2
    have h3 : HasDerivAt (fun a => a * Real.log a) (Real.log a + 1) a :=
      Real.hasDerivAt_mul_log ha0.ne'
    rw [show deriv (fun a => (a + r) * Real.log (a + r) - a * Real.log a) a =
        Real.log (a + r) + 1 - (Real.log a + 1) from (h1.sub h3).deriv]
    have : Real.log a < Real.log (a + r) := Real.log_lt_log ha0 (by linarith)
    linarith

lemma incr_le (a b r : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hr : 0 ≤ r) :
    gEnt (a + r) - gEnt a ≤ gEnt (b + r) - gEnt b := by
  rcases hr.eq_or_lt with h0 | hpos
  · subst h0; simp
  · exact (incr_strict r hpos).monotoneOn ha (le_trans ha hab) hab

lemma incr_lt (a b r : ℝ) (ha : 0 ≤ a) (hab : a < b) (hr : 0 < r) :
    gEnt (a + r) - gEnt a < gEnt (b + r) - gEnt b :=
  incr_strict r hr ha (le_trans ha hab.le) hab

lemma sum_Ico_tele (f : ℕ → ℝ) (a b : ℕ) (hab : a ≤ b) :
    ∑ m ∈ Ico a b, (f (m + 1) - f m) = f b - f a := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hb ih =>
    rw [Finset.sum_Ico_succ_top hb, ih]; ring

lemma sum_filter_gt_eq (k : Fin d) (F : ℕ → ℝ) :
    ∑ ℓ ∈ univ.filter (fun ℓ : Fin d => k < ℓ), F ℓ.val = ∑ m ∈ Ico (k.val + 1) d, F m := by
  apply Finset.sum_nbij' (fun ℓ => ℓ.val) (fun m => if h : m < d then (⟨m, h⟩ : Fin d) else k)
  · intro ℓ hℓ
    simp only [mem_filter, mem_univ, true_and, Fin.lt_iff_val_lt_val] at hℓ
    simp only [mem_Ico]; exact ⟨by omega, ℓ.isLt⟩
  · intro m hm
    simp only [mem_Ico] at hm
    simp only [mem_filter, mem_univ, true_and, dif_pos hm.2, Fin.lt_iff_val_lt_val]; omega
  · intro ℓ _; simp [ℓ.isLt]
  · intro m hm
    simp only [mem_Ico] at hm
    simp [dif_pos hm.2]
  · intro ℓ _; rfl

end S423

namespace S423

variable {d : ℕ}

section
variable (k : Fin d) (R δ : Fin d → ℝ)

/-- partial sums of the rates from row `k` up to (excluding) row `m` -/
noncomputable def Pn (m : ℕ) : ℝ := ∑ j ∈ univ.filter (fun j : Fin d => k ≤ j ∧ j.val < m), R j

lemma Pn_succ (m : ℕ) (hkm : k.val ≤ m) (hm : m < d) : Pn k R (m + 1) = Pn k R m + R ⟨m, hm⟩ := by
  unfold Pn
  have : univ.filter (fun j : Fin d => k ≤ j ∧ j.val < m + 1) =
      insert (⟨m, hm⟩ : Fin d) (univ.filter (fun j : Fin d => k ≤ j ∧ j.val < m)) := by
    ext j
    simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.le_iff_val_le_val, Fin.ext_iff]
    omega
  rw [this, sum_insert (by simp), add_comm]

lemma Pn_k : Pn k R k.val = 0 := by
  unfold Pn
  apply sum_eq_zero
  intro j hj
  simp only [mem_filter, mem_univ, true_and, Fin.le_iff_val_le_val] at hj
  omega

lemma Pn_nonneg (hR0 : ∀ ℓ, 0 ≤ R ℓ) (m : ℕ) : 0 ≤ Pn k R m :=
  sum_nonneg (fun j _ => hR0 j)

lemma Pn_d (hRk : ∀ ℓ, ℓ < k → R ℓ = 0) : Pn k R d = ∑ ℓ, R ℓ := by
  unfold Pn
  rw [← sum_filter_add_sum_filter_not univ (fun j : Fin d => k ≤ j ∧ j.val < d)]
  have : ∑ j ∈ univ.filter (fun j : Fin d => ¬ (k ≤ j ∧ j.val < d)), R j = 0 := by
    apply sum_eq_zero
    intro j hj
    simp only [mem_filter, mem_univ, true_and, not_and, not_lt] at hj
    apply hRk
    by_contra h
    push Not at h
    have := hj h
    have := j.isLt
    omega
  rw [this, add_zero]

lemma Pn_le (hδk : δ k = 0) (hR0 : ∀ ℓ, 0 ≤ R ℓ)
    (hadm : ∀ (ℓ : Fin d) (h : ℓ.val + 1 < d), k ≤ ℓ → R ℓ ≤ δ (nextRow ℓ h) - δ ℓ) :
    ∀ m (hkm : k.val < m) (hm : m < d), Pn k R m ≤ δ ⟨m, hm⟩ := by
  intro m hkm
  induction m, hkm using Nat.le_induction with
  | base =>
    intro hm
    rw [Pn_succ k R k.val le_rfl (by omega), Pn_k, zero_add]
    have := hadm k hm le_rfl
    have e : nextRow k hm = ⟨k.val + 1, hm⟩ := rfl
    rw [e, hδk, sub_zero] at this
    simpa using this
  | succ m hm ih =>
    intro hm1
    rw [Pn_succ k R m (by omega) (by omega)]
    have h1 := ih (by omega)
    have h2 := hadm ⟨m, by omega⟩ hm1 (by simp only [Fin.le_iff_val_le_val]; omega)
    have e : nextRow (⟨m, by omega⟩ : Fin d) hm1 = ⟨m + 1, hm1⟩ := rfl
    rw [e] at h2
    linarith

/-- lift a function on `Fin d` to `ℕ` -/
noncomputable def lift (G : Fin d → ℝ) (m : ℕ) : ℝ := if h : m < d then G ⟨m, h⟩ else 0

lemma sum_gt_lift (G : Fin d → ℝ) :
    ∑ ℓ ∈ univ.filter (fun ℓ : Fin d => k < ℓ), G ℓ = ∑ m ∈ Ico (k.val + 1) d, lift G m := by
  rw [← sum_filter_gt_eq k (lift G)]
  apply sum_congr rfl
  intro ℓ _
  simp [lift, ℓ.isLt]

/-- the decomposition of the rate into nonpositive terms -/
lemma phi_eq (hRk : ∀ ℓ, ℓ < k → R ℓ = 0) :
    phiRate k R δ = ∑ m ∈ Ico (k.val + 1) d,
      ((gEnt (Pn k R m + lift R m) - gEnt (Pn k R m)) -
        (gEnt (lift δ m + lift R m) - gEnt (lift δ m))) := by
  unfold phiRate
  have hk1 : k.val + 1 ≤ d := k.isLt
  have h1 : gEnt (∑ ℓ, R ℓ) - gEnt (R k) = ∑ m ∈ Ico (k.val + 1) d,
      (gEnt (Pn k R m + lift R m) - gEnt (Pn k R m)) := by
    have hlift : ∀ m ∈ Ico (k.val + 1) d, Pn k R m + lift R m = Pn k R (m + 1) := by
      intro m hm
      simp only [mem_Ico] at hm
      rw [Pn_succ k R m (by omega) hm.2]
      simp [lift, dif_pos hm.2]
    symm
    calc ∑ m ∈ Ico (k.val + 1) d, (gEnt (Pn k R m + lift R m) - gEnt (Pn k R m))
        = ∑ m ∈ Ico (k.val + 1) d, (gEnt (Pn k R (m + 1)) - gEnt (Pn k R m)) :=
          sum_congr rfl (fun m hm => by rw [hlift m hm])
      _ = gEnt (Pn k R d) - gEnt (Pn k R (k.val + 1)) :=
          sum_Ico_tele (fun m => gEnt (Pn k R m)) _ _ hk1
      _ = gEnt (∑ ℓ, R ℓ) - gEnt (R k) := by
          rw [Pn_d k R hRk, Pn_succ k R k.val le_rfl k.isLt, Pn_k, zero_add]
  have h2 : ∑ ℓ ∈ univ.filter (fun ℓ : Fin d => k < ℓ), (gEnt (δ ℓ) - gEnt (δ ℓ + R ℓ)) =
      ∑ m ∈ Ico (k.val + 1) d, (gEnt (lift δ m) - gEnt (lift δ m + lift R m)) := by
    rw [sum_gt_lift k (fun ℓ => gEnt (δ ℓ) - gEnt (δ ℓ + R ℓ))]
    apply sum_congr rfl
    intro m hm
    simp only [mem_Ico] at hm
    simp [lift, dif_pos hm.2]
  rw [h1, h2, ← sum_add_distrib]
  apply sum_congr rfl
  intro m _
  ring

end

end S423

namespace S423

variable {d : ℕ}

section
variable (k : Fin d) (R δ : Fin d → ℝ) (hR0 : ∀ ℓ, 0 ≤ R ℓ) (hRk : ∀ ℓ, ℓ < k → R ℓ = 0)
  (hδk : δ k = 0)
  (hadm : ∀ (ℓ : Fin d) (h : ℓ.val + 1 < d), k ≤ ℓ → R ℓ ≤ δ (nextRow ℓ h) - δ ℓ)
include hR0 hRk hδk hadm

lemma term_nonpos (m : ℕ) (hm : m ∈ Ico (k.val + 1) d) :
    (gEnt (Pn k R m + lift R m) - gEnt (Pn k R m)) -
      (gEnt (lift δ m + lift R m) - gEnt (lift δ m)) ≤ 0 := by
  simp only [mem_Ico] at hm
  have h1 := Pn_le k R δ hδk hR0 hadm m (by omega) hm.2
  have hl : lift δ m = δ ⟨m, hm.2⟩ := by simp [lift, dif_pos hm.2]
  have hr : lift R m = R ⟨m, hm.2⟩ := by simp [lift, dif_pos hm.2]
  rw [hl, hr]
  have := incr_le (Pn k R m) (δ ⟨m, hm.2⟩) (R ⟨m, hm.2⟩) (Pn_nonneg k R hR0 m) h1 (hR0 _)
  linarith

lemma term_zero_iff (m : ℕ) (hm : m ∈ Ico (k.val + 1) d) :
    (gEnt (Pn k R m + lift R m) - gEnt (Pn k R m)) -
      (gEnt (lift δ m + lift R m) - gEnt (lift δ m)) = 0 ↔
      (lift R m = 0 ∨ Pn k R m = lift δ m) := by
  simp only [mem_Ico] at hm
  have h1 := Pn_le k R δ hδk hR0 hadm m (by omega) hm.2
  have hl : lift δ m = δ ⟨m, hm.2⟩ := by simp [lift, dif_pos hm.2]
  have hr : lift R m = R ⟨m, hm.2⟩ := by simp [lift, dif_pos hm.2]
  rw [hl, hr]
  constructor
  · intro h
    by_contra hc
    push Not at hc
    have hpos : 0 < R ⟨m, hm.2⟩ := lt_of_le_of_ne (hR0 _) (Ne.symm hc.1)
    have hlt : Pn k R m < δ ⟨m, hm.2⟩ := lt_of_le_of_ne h1 hc.2
    have := incr_lt (Pn k R m) (δ ⟨m, hm.2⟩) (R ⟨m, hm.2⟩) (Pn_nonneg k R hR0 m) hlt hpos
    linarith
  · rintro (h | h)
    · rw [h]; simp
    · rw [h]; ring

lemma phi_nonpos : phiRate k R δ ≤ 0 := by
  rw [phi_eq k R δ hRk]
  exact sum_nonpos (fun m hm => term_nonpos k R δ hR0 hRk hδk hadm m hm)

lemma phi_zero_iff : phiRate k R δ = 0 ↔
    ∀ m ∈ Ico (k.val + 1) d, (lift R m = 0 ∨ Pn k R m = lift δ m) := by
  rw [phi_eq k R δ hRk, sum_eq_zero_iff_of_nonpos (fun m hm => term_nonpos k R δ hR0 hRk hδk hadm m hm)]
  constructor
  · intro h m hm; exact (term_zero_iff k R δ hR0 hRk hδk hadm m hm).mp (h m hm)
  · intro h m hm; exact (term_zero_iff k R δ hR0 hRk hδk hadm m hm).mpr (h m hm)

lemma delta_mono (m : ℕ) (hkm : k.val ≤ m) (hm : m + 1 < d) :
    δ ⟨m, by omega⟩ ≤ δ ⟨m + 1, hm⟩ := by
  have := hadm ⟨m, by omega⟩ hm (by simp only [Fin.le_iff_val_le_val]; omega)
  have e : nextRow (⟨m, by omega⟩ : Fin d) hm = ⟨m + 1, hm⟩ := rfl
  rw [e] at this
  linarith [hR0 ⟨m, by omega⟩]

/-- propagation: once the partial sum falls below the gap, all later rates vanish -/
lemma propagate (E : ∀ m ∈ Ico (k.val + 1) d, (lift R m = 0 ∨ Pn k R m = lift δ m))
    (m0 : ℕ) (hk0 : k.val < m0) (hm0 : m0 < d) (hlt : Pn k R m0 < δ ⟨m0, hm0⟩) :
    ∀ m (h0 : m0 ≤ m) (hm : m < d), Pn k R m < δ ⟨m, hm⟩ ∧ R ⟨m, hm⟩ = 0 := by
  intro m h0
  induction m, h0 using Nat.le_induction with
  | base =>
    intro hm
    refine ⟨hlt, ?_⟩
    rcases E m0 (by simp only [mem_Ico]; omega) with h | h
    · simpa [lift, dif_pos hm0] using h
    · exfalso; simp only [lift, dif_pos hm0] at h; linarith
  | succ m hm ih =>
    intro hm1
    obtain ⟨h1, h2⟩ := ih (by omega)
    have hP : Pn k R (m + 1) = Pn k R m := by
      rw [Pn_succ k R m (by omega) (by omega), h2, add_zero]
    have hd := delta_mono k R δ hR0 hRk hδk hadm m (by omega) hm1
    have hlt' : Pn k R (m + 1) < δ ⟨m + 1, hm1⟩ := by rw [hP]; linarith
    refine ⟨hlt', ?_⟩
    rcases E (m + 1) (by simp only [mem_Ico]; omega) with h | h
    · simpa [lift, dif_pos hm1] using h
    · exfalso; simp only [lift, dif_pos hm1] at h; linarith

lemma Pn_const_after (m0 : ℕ) (hk0 : k.val ≤ m0)
    (hz : ∀ m (h0 : m0 ≤ m) (hm : m < d), R ⟨m, hm⟩ = 0) :
    ∀ m, m0 ≤ m → m ≤ d → Pn k R m = Pn k R m0 := by
  intro m h0
  induction m, h0 using Nat.le_induction with
  | base => intro _; rfl
  | succ m hm ih =>
    intro hm1
    rw [Pn_succ k R m (by omega) (by omega), hz m hm (by omega), add_zero, ih (by omega)]

end

end S423

namespace S423

variable {d : ℕ}

section
variable (k : Fin d) (R δ : Fin d → ℝ) (hR0 : ∀ ℓ, 0 ≤ R ℓ) (hRk : ∀ ℓ, ℓ < k → R ℓ = 0)
  (hδk : δ k = 0)
  (hadm : ∀ (ℓ : Fin d) (h : ℓ.val + 1 < d), k ≤ ℓ → R ℓ ≤ δ (nextRow ℓ h) - δ ℓ)
include hR0 hRk hδk hadm

lemma Pn_mono (a b : ℕ) (hab : a ≤ b) : Pn k R a ≤ Pn k R b := by
  unfold Pn
  apply sum_le_sum_of_subset_of_nonneg
  · intro j hj
    simp only [mem_filter, mem_univ, true_and] at hj ⊢
    exact ⟨hj.1, by omega⟩
  · intro j _ _; exact hR0 j

theorem rates_iff :
    (∀ m ∈ Ico (k.val + 1) d, (lift R m = 0 ∨ Pn k R m = lift δ m)) ↔
      R = overhangRates (fun ℓ => if ℓ < k then 0 else -δ ℓ) k (∑ ℓ, R ℓ) := by
  set x : Fin d → ℝ := fun ℓ => if ℓ < k then 0 else -δ ℓ with hx
  set Rt := ∑ ℓ, R ℓ with hRt
  have hRt0 : 0 ≤ Rt := sum_nonneg (fun j _ => hR0 j)
  have hxk : x k = 0 := by simp [hx, hδk]
  have hxge : ∀ j : Fin d, k ≤ j → x j = -δ j := by
    intro j hj; simp [hx, not_lt.mpr hj]
  have hd0 : 0 < d := Fin.pos k
  -- terminal row facts
  set C := univ.filter (fun i : Fin d => ∀ h : i.val + 1 < d, Rt < x k - x (nextRow i h)) with hC
  have hne : C.Nonempty := by
    refine ⟨⟨d - 1, by omega⟩, ?_⟩
    simp only [hC, mem_filter, mem_univ, true_and]
    intro h; omega
  set t := realTerminal x k Rt with htdef
  have ht : t = C.min' hne := by rw [htdef]; unfold realTerminal; rw [dif_pos hne]
  have htc : ∀ h : t.val + 1 < d, Rt < x k - x (nextRow t h) := by
    have := min'_mem C hne
    rw [← ht, hC, mem_filter] at this
    exact this.2
  have htmin : ∀ i : Fin d, (∀ h : i.val + 1 < d, Rt < x k - x (nextRow i h)) → t ≤ i := by
    intro i hi; rw [ht]; exact min'_le C i (by rw [hC, mem_filter]; exact ⟨mem_univ _, hi⟩)
  have hkt : k ≤ t := by
    by_contra hlt
    push Not at hlt
    have h1 : t.val + 1 < d := by have := k.isLt; simp only [Fin.lt_iff_val_lt_val] at hlt; omega
    have := htc h1
    have hx1 : x (nextRow t h1) = 0 := by
      by_cases h2 : nextRow t h1 < k
      · simp [hx, h2]
      · have : nextRow t h1 = k := by
          apply le_antisymm _ (not_lt.mp h2)
          simp only [nextRow, Fin.le_iff_val_le_val]; simp only [Fin.lt_iff_val_lt_val] at hlt; omega
        rw [this, hxk]
    rw [hxk, hx1] at this
    linarith
  have hT2 : ∀ m (hkm : k.val ≤ m) (hmt : m < t.val), ∃ h : m + 1 < d, δ ⟨m + 1, h⟩ ≤ Rt := by
    intro m hkm hmt
    have hm : m < d := by have := t.isLt; omega
    have hnc : ¬ ∀ h : m + 1 < d, Rt < x k - x (nextRow (⟨m, hm⟩ : Fin d) h) := by
      intro hc
      have := htmin ⟨m, hm⟩ hc
      simp only [Fin.le_iff_val_le_val] at this
      omega
    push Not at hnc
    obtain ⟨h, h2⟩ := hnc
    refine ⟨h, ?_⟩
    have e : nextRow (⟨m, hm⟩ : Fin d) h = ⟨m + 1, h⟩ := rfl
    rw [e, hxk, hxge ⟨m + 1, h⟩ (by simp only [Fin.le_iff_val_le_val]; omega)] at h2
    linarith
  have hT3 : ∀ h : t.val + 1 < d, Rt < δ ⟨t.val + 1, h⟩ := by
    intro h
    have := htc h
    have e : nextRow t h = ⟨t.val + 1, h⟩ := rfl
    rw [e, hxk, hxge ⟨t.val + 1, h⟩ (by simp only [Fin.le_iff_val_le_val]; omega)] at this
    linarith
  have hPd : Pn k R d = Rt := Pn_d k R hRk
  have hov : ∀ ℓ : Fin d, overhangRates x k Rt ℓ =
      if ℓ < k then 0 else if ℓ < t then (if h : ℓ.val + 1 < d then x ℓ - x (nextRow ℓ h) else 0)
      else if ℓ = t then Rt - (x k - x t) else 0 := fun ℓ => rfl
  constructor
  · intro E
    have C0 : Pn k R k.val = 0 := Pn_k k R
    have C1 : ∀ m (hkm : k.val < m) (hmt : m ≤ t.val) (hm : m < d), Pn k R m = δ ⟨m, hm⟩ := by
      intro m hkm hmt hm
      have hle := Pn_le k R δ hδk hR0 hadm m hkm hm
      by_contra hne'
      have hlt : Pn k R m < δ ⟨m, hm⟩ := lt_of_le_of_ne hle hne'
      have hprop := propagate k R δ hR0 hRk hδk hadm E m hkm hm hlt
      have hconst := Pn_const_after k R δ hR0 hRk hδk hadm m hkm.le
        (fun j hj hjd => (hprop j hj hjd).2) d (by omega) le_rfl
      obtain ⟨h, h2⟩ := hT2 (m - 1) (by omega) (by omega)
      have e : (⟨m - 1 + 1, h⟩ : Fin d) = ⟨m, hm⟩ := by ext; simp only; omega
      rw [e] at h2
      rw [hPd] at hconst
      linarith
    have C2 : ∀ j : Fin d, t < j → R j = 0 := by
      intro j hj
      have ht1 : t.val + 1 < d := by have := j.isLt; simp only [Fin.lt_iff_val_lt_val] at hj; omega
      have h1 : Pn k R (t.val + 1) ≤ Rt := by rw [← hPd]; exact Pn_mono k R δ hR0 hRk hδk hadm _ _ (by omega)
      have h2 := hT3 ht1
      have hprop := propagate k R δ hR0 hRk hδk hadm E (t.val + 1)
        (by simp only [Fin.le_iff_val_le_val] at hkt; omega) ht1 (by linarith)
      have := (hprop j.val (by simp only [Fin.lt_iff_val_lt_val] at hj; omega) j.isLt).2
      simpa using this
    have hPt : Pn k R t.val = δ t := by
      by_cases hkt' : k = t
      · rw [← hkt', C0, hδk]
      · have := C1 t.val (Fin.lt_iff_val_lt_val.mp (lt_of_le_of_ne hkt hkt')) le_rfl t.isLt
        exact this
    funext ℓ
    rw [hov ℓ]
    by_cases h1 : ℓ < k
    · rw [if_pos h1]; exact hRk ℓ h1
    · rw [if_neg h1]
      by_cases h2 : ℓ < t
      · rw [if_pos h2]
        have hl1 : ℓ.val + 1 < d := by have := t.isLt; simp only [Fin.lt_iff_val_lt_val] at h2; omega
        rw [dif_pos hl1]
        have e1 := Pn_succ k R ℓ.val (by simp only [not_lt, Fin.le_iff_val_le_val] at h1; omega) ℓ.isLt
        have e2 := C1 (ℓ.val + 1) (by simp only [not_lt, Fin.le_iff_val_le_val] at h1; omega)
          (by simp only [Fin.lt_iff_val_lt_val] at h2; omega) hl1
        have e3 : Pn k R ℓ.val = δ ℓ := by
          by_cases hkl : k = ℓ
          · rw [← hkl, C0, hδk]
          · have := C1 ℓ.val (Fin.lt_iff_val_lt_val.mp (lt_of_le_of_ne (not_lt.mp h1) hkl))
              (by simp only [Fin.lt_iff_val_lt_val] at h2; omega) ℓ.isLt
            exact this
        have e4 : nextRow ℓ hl1 = ⟨ℓ.val + 1, hl1⟩ := rfl
        rw [e4, hxge ℓ (not_lt.mp h1), hxge ⟨ℓ.val + 1, hl1⟩ (by
          simp only [not_lt, Fin.le_iff_val_le_val] at h1 ⊢; omega)]
        have : R ⟨ℓ.val, ℓ.isLt⟩ = R ℓ := rfl
        rw [this] at e1
        linarith
      · rw [if_neg h2]
        by_cases h3 : ℓ = t
        · rw [if_pos h3, h3, hxk, hxge t hkt]
          -- R t = Rt - δ t
          have hz : ∀ m (h0 : t.val + 1 ≤ m) (hm : m < d), R ⟨m, hm⟩ = 0 :=
            fun m h0 hm => C2 ⟨m, hm⟩ (by simp only [Fin.lt_iff_val_lt_val]; omega)
          have hc := Pn_const_after k R δ hR0 hRk hδk hadm (t.val + 1)
            (by simp only [Fin.le_iff_val_le_val] at hkt; omega) hz d t.isLt le_rfl
          have hs := Pn_succ k R t.val (by simp only [Fin.le_iff_val_le_val] at hkt; omega) t.isLt
          rw [hPd, hs, hPt] at hc
          have : R ⟨t.val, t.isLt⟩ = R t := rfl
          rw [this] at hc
          linarith
        · rw [if_neg h3]
          exact C2 ℓ (lt_of_le_of_ne (not_lt.mp h2) (Ne.symm h3))
  · intro hR
    have hRval : ∀ ℓ : Fin d, R ℓ = overhangRates x k Rt ℓ := fun ℓ => congrFun hR ℓ
    intro m hm
    simp only [mem_Ico] at hm
    by_cases hmt : m ≤ t.val
    · right
      have key : ∀ j (hkj : k.val ≤ j) (hjt : j ≤ t.val) (hj : j < d), Pn k R j = δ ⟨j, hj⟩ := by
        intro j hkj
        induction j, hkj using Nat.le_induction with
        | base => intro _ _; rw [Pn_k, Fin.eta, hδk]
        | succ j hj ih =>
          intro hjt hj1
          rw [Pn_succ k R j hj (by omega), ih (by omega) (by omega)]
          have hjt' : (⟨j, by omega⟩ : Fin d) < t := by simp only [Fin.lt_iff_val_lt_val]; omega
          have hjk : ¬ (⟨j, by omega⟩ : Fin d) < k := by simp only [Fin.lt_iff_val_lt_val, not_lt]; omega
          rw [hRval, hov, if_neg hjk, if_pos hjt', dif_pos hj1]
          have e4 : nextRow (⟨j, by omega⟩ : Fin d) hj1 = ⟨j + 1, hj1⟩ := rfl
          rw [e4, hxge ⟨j, by omega⟩ (not_lt.mp hjk), hxge ⟨j + 1, hj1⟩ (by
            simp only [Fin.le_iff_val_le_val]; omega)]
          ring
      rw [key m (by omega) hmt hm.2]
      simp [lift, dif_pos hm.2]
    · left
      push Not at hmt
      have hmk : ¬ (⟨m, hm.2⟩ : Fin d) < k := by simp only [Fin.lt_iff_val_lt_val, not_lt]; omega
      have hmt' : ¬ (⟨m, hm.2⟩ : Fin d) < t := by simp only [Fin.lt_iff_val_lt_val, not_lt]; omega
      have hmt'' : (⟨m, hm.2⟩ : Fin d) ≠ t := by intro h; rw [← h] at hmt; simp at hmt
      simp only [lift, dif_pos hm.2]
      rw [hRval, hov, if_neg hmk, if_neg hmt', if_neg hmt'']

end

end S423
theorem solution {d : ℕ} (k : Fin d) (Rinf δ : Fin d → ℝ) (hR0 : ∀ ℓ, 0 ≤ Rinf ℓ)
    (hRk : ∀ ℓ, ℓ < k → Rinf ℓ = 0) (hδk : δ k = 0) (hδ : ∀ ℓ, k < ℓ → 0 < δ ℓ)
    (hadm : ∀ (ℓ : Fin d) (h : ℓ.val + 1 < d), k ≤ ℓ → Rinf ℓ ≤ δ (nextRow ℓ h) - δ ℓ)
    (ς : ℕ → YD d) (hς : ∀ n, ς n ∈ partitionsOf d n) (mv : ℕ → Fin d → ℕ)
    (hmv : ∀ n (i : Fin d) (h : i.val + 1 < d), (mv n i : ℤ) ≤ ς n i - ς n (nextRow i h))
    (hmlim : ∀ ℓ, Tendsto (fun n : ℕ => (mv n ℓ : ℝ) / n) atTop (𝓝 (Rinf ℓ)))
    (hΔlim : ∀ ℓ, k < ℓ → Tendsto (fun n : ℕ => ((ς n k - ς n ℓ : ℤ) : ℝ) / n) atTop (𝓝 (δ ℓ)))
    (tt : ℕ → ℕ) :
    (∃ η : ℕ → ℝ, Tendsto η atTop (𝓝 0) ∧ ∀ᶠ n in atTop,
      intensiveNumerator (ς n) k (mv n) tt ≤
        Real.exp ((n : ℝ) * phiRate k Rinf δ + (n : ℝ) * η n)) ∧
    phiRate k Rinf δ ≤ 0 ∧
    (phiRate k Rinf δ = 0 ↔
      Rinf = overhangRates (fun ℓ => if ℓ < k then 0 else -δ ℓ) k (∑ ℓ, Rinf ℓ)) :=
  ⟨S422_main k Rinf δ hR0 hRk hδ ς hς mv hmv hmlim hΔlim tt,
   S423.phi_nonpos k Rinf δ hR0 hRk hδk hadm,
   (S423.phi_zero_iff k Rinf δ hR0 hRk hδk hadm).trans (S423.rates_iff k Rinf δ hR0 hRk hδk hadm)⟩
