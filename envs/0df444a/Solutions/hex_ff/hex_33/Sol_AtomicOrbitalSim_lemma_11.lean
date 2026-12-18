-- Prove2me | solution 1 for AtomicOrbitalSim.lemma_11
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T19:56:00.939484+00:00
-- url     : https://prove2.me/submissions/44170364-1d2c-4125-abfd-545ffbfad8aa

import Mathlib
import Definitions.hex_c1.hex_6f.Def_AtomicOrbitalSim_Basic
import Definitions.hex_fa.hex_7f.Def_AtomicOrbitalSim_Coefficients
import Theorems.hex_51.hex_75.Thm_AtomicOrbitalSim_lemma_10

set_option autoImplicit false

open MeasureTheory

open AtomicOrbitalSim

/-- Packing in a finite-dimensional inner product space with a Haar measure. -/
private lemma pack_card_gen {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] (μ : Measure F)
    [μ.IsAddHaarMeasure] {n : ℕ} (q : Fin n → F) (δ : ℝ) (hδ : 0 < δ)
    (hsep : ∀ I J, I ≠ J → δ ≤ ‖q I - q J‖) (I : Fin n) (s : ℝ) (hs : 0 ≤ s) :
    ((Finset.univ.filter (fun J => ‖q I - q J‖ ≤ s)).card : ℝ) * (δ / 2) ^ (Module.finrank ℝ F) ≤
      (s + δ / 2) ^ (Module.finrank ℝ F) := by
  set T := Finset.univ.filter (fun J => ‖q I - q J‖ ≤ s) with hT
  have hδ2 : (0:ℝ) < δ / 2 := by positivity
  have hdisj : (T : Set (Fin n)).PairwiseDisjoint (fun J => Metric.ball (q J) (δ / 2)) := by
    intro J _ K _ hJK
    simp only [Function.onFun]
    rw [Set.disjoint_left]
    intro x hxJ hxK
    have h1 := hsep J K hJK
    rw [Metric.mem_ball] at hxJ hxK
    have h2 : dist (q J) (q K) ≤ dist x (q J) + dist x (q K) := dist_triangle_left _ _ _
    rw [dist_eq_norm] at h2
    linarith
  have hsub : (⋃ J ∈ T, Metric.ball (q J) (δ / 2)) ⊆ Metric.ball (q I) (s + δ / 2) := by
    intro x hx
    simp only [Set.mem_iUnion] at hx
    obtain ⟨J, hJ, hxJ⟩ := hx
    rw [Metric.mem_ball] at hxJ ⊢
    have hJ' : ‖q I - q J‖ ≤ s := (Finset.mem_filter.mp hJ).2
    have h3 : dist (q J) (q I) = ‖q I - q J‖ := by rw [dist_eq_norm, norm_sub_rev]
    calc dist x (q I) ≤ dist x (q J) + dist (q J) (q I) := dist_triangle _ _ _
      _ < s + δ / 2 := by linarith
  have hvol := measure_mono (μ := μ) hsub
  rw [measure_biUnion_finset hdisj (fun J _ => measurableSet_ball)] at hvol
  simp only [Measure.addHaar_ball_of_pos μ _ hδ2] at hvol
  rw [Measure.addHaar_ball_of_pos μ _ (by positivity : (0:ℝ) < s + δ / 2),
    Finset.sum_const, nsmul_eq_mul] at hvol
  set V := μ (Metric.ball 0 1)
  have hV0 : V ≠ 0 := (Metric.measure_ball_pos μ (0 : F) one_pos).ne'
  have hVt : V ≠ ⊤ := measure_ball_lt_top.ne
  rw [← mul_assoc] at hvol
  have h4 := (ENNReal.mul_le_mul_iff_left hV0 hVt).mp hvol
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)] at h4
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h4

/-- The counting bound `#{J : |r_I − r_J| ≤ s} ≤ (3s/δ)^d` for `s ≥ δ` in dimension `≤ d`. -/
private lemma count_gen {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] {n d : ℕ} (q : Fin n → F)
    (hdim : Module.finrank ℝ F ≤ d) (δ : ℝ) (hδ : 0 < δ)
    (hsep : ∀ I J, I ≠ J → δ ≤ ‖q I - q J‖) (I : Fin n) (s : ℝ) (hs : δ ≤ s) :
    ((Finset.univ.filter (fun J => ‖q I - q J‖ ≤ s)).card : ℝ) ≤ (3 * s / δ) ^ d := by
  have h1 := pack_card_gen (Measure.addHaar : Measure F) q δ hδ hsep I s (by linarith)
  set k := Module.finrank ℝ F
  have hδ2 : (0:ℝ) < (δ / 2) ^ k := by positivity
  have hratio : 1 ≤ (s + δ / 2) / (δ / 2) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  have h2 : ((Finset.univ.filter (fun J => ‖q I - q J‖ ≤ s)).card : ℝ) ≤
      ((s + δ / 2) / (δ / 2)) ^ k := by
    rw [div_pow, le_div_iff₀ hδ2]
    exact h1
  have h3 : ((s + δ / 2) / (δ / 2)) ^ k ≤ ((s + δ / 2) / (δ / 2)) ^ d :=
    pow_le_pow_right₀ hratio hdim
  have h4 : ((s + δ / 2) / (δ / 2)) ^ d ≤ (3 * s / δ) ^ d := by
    apply pow_le_pow_left₀ (by positivity)
    rw [div_le_div_iff₀ (by positivity) hδ]
    nlinarith
  linarith

/-- The counting bound for nuclei in a `d`-dimensional configuration. -/
private lemma count_E3 (d : ℕ) (δ : ℝ) (hδ : 0 < δ) {n : ℕ} (r : Fin n → E3)
    (hsep : IsSeparated r δ) (hdim : IsDimConfig d r) (I : Fin n) :
    ∀ s : ℝ, δ ≤ s →
      ((Finset.univ.filter (fun J => ‖r I - r J‖ ≤ s)).card : ℝ) ≤ (3 * s / δ) ^ d := by
  intro s hs
  set V := vectorSpan ℝ (Set.range r) with hV
  have hmem : ∀ J, r J - r I ∈ V := fun J =>
    vsub_mem_vectorSpan ℝ (Set.mem_range_self J) (Set.mem_range_self I)
  let q : Fin n → V := fun J => ⟨r J - r I, hmem J⟩
  have hq : ∀ J K, ‖q J - q K‖ = ‖r J - r K‖ := by
    intro J K
    show ‖((r J - r I) - (r K - r I) : E3)‖ = _
    congr 1
    abel
  have hsepq : ∀ J K, J ≠ K → δ ≤ ‖q J - q K‖ := by
    intro J K hJK
    rw [hq]
    exact hsep J K hJK
  have h := count_gen q hdim δ hδ hsepq I s hs
  simpa only [hq] using h

/-- Multiscale bound: for `t ≥ δ`, `1/t ≤ Σ_{k<K} 1[t < 2^{k+1}δ]/(2^kδ) + 1/(2^Kδ)`. -/
private lemma inv_le_scales (δ : ℝ) (hδ : 0 < δ) (t : ℝ) (ht : δ ≤ t) (K : ℕ) :
    1 / t ≤ ∑ k ∈ Finset.range K, (if t < 2 ^ (k + 1) * δ then 1 / (2 ^ k * δ) else 0) +
      1 / (2 ^ K * δ) := by
  have ht0 : 0 < t := lt_of_lt_of_le hδ ht
  induction K with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, pow_zero, one_mul, zero_add]
    exact one_div_le_one_div_of_le hδ ht
  | succ K ih =>
    rw [Finset.sum_range_succ]
    have hnn : 0 ≤ ∑ k ∈ Finset.range K,
        (if t < 2 ^ (k + 1) * δ then 1 / (2 ^ k * δ) else (0:ℝ)) := by
      apply Finset.sum_nonneg
      intro k _
      split_ifs <;> positivity
    by_cases h : t < 2 ^ (K + 1) * δ
    · rw [if_pos h]
      have : (0:ℝ) ≤ 1 / (2 ^ (K + 1) * δ) := by positivity
      linarith
    · rw [if_neg h]
      push_neg at h
      have h1 : 1 / t ≤ 1 / (2 ^ (K + 1) * δ) := one_div_le_one_div_of_le (by positivity) h
      linarith

/-- The inverse-distance sum, for any number `K` of scales. -/
private lemma inv_sum_scales {d n : ℕ} (hd : 1 ≤ d) (δ : ℝ) (hδ : 0 < δ)
    (r : Fin n → E3) (hsep : IsSeparated r δ) (I : Fin n)
    (hcount : ∀ s : ℝ, δ ≤ s →
      ((Finset.univ.filter (fun J => ‖r I - r J‖ ≤ s)).card : ℝ) ≤ (3 * s / δ) ^ d) (K : ℕ) :
    ∑ J ∈ Finset.univ.filter (fun J => J ≠ I), 1 / ‖r I - r J‖ ≤
      (1 / δ) * ((6:ℝ) ^ d * ∑ k ∈ Finset.range K, ((2:ℝ) ^ (d - 1)) ^ k + n / 2 ^ K) := by
  set A := Finset.univ.filter (fun J => J ≠ I) with hA
  have hAδ : ∀ J ∈ A, δ ≤ ‖r I - r J‖ := by
    intro J hJ
    have hJI : J ≠ I := (Finset.mem_filter.mp hJ).2
    exact hsep I J (Ne.symm hJI)
  calc ∑ J ∈ A, 1 / ‖r I - r J‖
      ≤ ∑ J ∈ A, (∑ k ∈ Finset.range K,
          (if ‖r I - r J‖ < 2 ^ (k + 1) * δ then 1 / (2 ^ k * δ) else 0) + 1 / (2 ^ K * δ)) :=
        Finset.sum_le_sum (fun J hJ => inv_le_scales δ hδ _ (hAδ J hJ) K)
    _ = ∑ k ∈ Finset.range K, ((A.filter (fun J => ‖r I - r J‖ < 2 ^ (k + 1) * δ)).card : ℝ) *
          (1 / (2 ^ k * δ)) + (A.card : ℝ) * (1 / (2 ^ K * δ)) := by
        rw [Finset.sum_add_distrib, Finset.sum_comm, Finset.sum_const, nsmul_eq_mul]
        congr 1
        refine Finset.sum_congr rfl (fun k _ => ?_)
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ k ∈ Finset.range K, ((6:ℝ) * 2 ^ k) ^ d * (1 / (2 ^ k * δ)) +
          (n : ℝ) * (1 / (2 ^ K * δ)) := by
        gcongr with k hk
        · have hsub : A.filter (fun J => ‖r I - r J‖ < 2 ^ (k + 1) * δ) ⊆
              Finset.univ.filter (fun J => ‖r I - r J‖ ≤ 2 ^ (k + 1) * δ) := by
            intro J hJ
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hJ ⊢
            exact hJ.2.le
          have hcard : ((A.filter (fun J => ‖r I - r J‖ < 2 ^ (k + 1) * δ)).card : ℝ) ≤
              ((Finset.univ.filter (fun J => ‖r I - r J‖ ≤ 2 ^ (k + 1) * δ)).card : ℝ) := by
            exact_mod_cast Finset.card_le_card hsub
          have h := hcard.trans (hcount (2 ^ (k + 1) * δ)
            (by
              have : (1:ℝ) ≤ 2 ^ (k + 1) := one_le_pow₀ (by norm_num)
              nlinarith))
          have e : 3 * (2 ^ (k + 1) * δ) / δ = 6 * 2 ^ k := by
            field_simp
            ring
          rw [e] at h
          exact h
        · have : A.card ≤ n := by
            calc A.card ≤ Finset.univ.card := Finset.card_le_card (Finset.filter_subset _ _)
              _ = n := by simp
          exact_mod_cast this
    _ = (1 / δ) * ((6:ℝ) ^ d * ∑ k ∈ Finset.range K, ((2:ℝ) ^ (d - 1)) ^ k + n / 2 ^ K) := by
        rw [mul_add, Finset.mul_sum, Finset.mul_sum]
        congr 1
        · refine Finset.sum_congr rfl (fun k _ => ?_)
          have hd' : ((2:ℝ) ^ k) ^ d = 2 ^ k * ((2:ℝ) ^ (d - 1)) ^ k := by
            rw [← pow_mul, ← pow_mul, ← pow_add]
            congr 1
            obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
            simp only [Nat.add_sub_cancel]
            ring
          rw [mul_pow, hd']
          field_simp
        · field_simp

private lemma geom_le_aux (q : ℝ) (hq : 2 ≤ q) (K : ℕ) : ∑ k ∈ Finset.range K, q ^ k ≤ q ^ K := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, pow_succ]
    have : 0 ≤ q ^ K := by positivity
    nlinarith

private lemma part13 (d : ℕ) (hd : 1 ≤ d) (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 1 ≤ n → ∀ r : Fin n → E3,
      IsSeparated r δ → IsDimConfig d r → ∀ I : Fin n,
        ∑ J ∈ Finset.univ.filter (fun J => J ≠ I), 1 / ‖r I - r J‖ ≤ C * gd d n := by
  rcases Nat.lt_or_ge d 2 with hd1 | hd2
  · -- d = 1
    have hd1' : d = 1 := by omega
    subst hd1'
    refine ⟨13 / (δ * Real.log 2), by have := Real.log_pos (by norm_num : (1:ℝ) < 2); positivity, ?_⟩
    intro n hn r hsep hdim I
    have hcnt := count_E3 _ δ hδ r hsep hdim I
    have hgd : gd 1 n = Real.log n := by simp [gd]
    rw [hgd]
    rcases Nat.lt_or_ge n 2 with hn1 | hn2
    · -- n = 1: the sum is empty
      have hn1' : n = 1 := by omega
      subst hn1'
      have hempty : Finset.univ.filter (fun J : Fin 1 => J ≠ I) = ∅ := by
        ext J
        simp [Fin.eq_zero J, Fin.eq_zero I]
      rw [hempty, Finset.sum_empty]
      simp
    · have hn0 : (0:ℝ) < n := by positivity
      have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hlogn : Real.log 2 ≤ Real.log n :=
        Real.log_le_log (by norm_num) (by exact_mod_cast hn2)
      set K := ⌈Real.logb 2 n⌉₊ with hK
      have hlb : 0 ≤ Real.logb 2 n := Real.logb_nonneg (by norm_num) (by exact_mod_cast hn)
      have hK1 : (n : ℝ) ≤ 2 ^ K := by
        have h1 : Real.logb 2 n ≤ K := Nat.le_ceil _
        have h2 : (2:ℝ) ^ (Real.logb 2 n) ≤ (2:ℝ) ^ (K : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) h1
        rwa [Real.rpow_logb (by norm_num) (by norm_num) hn0, Real.rpow_natCast] at h2
      have hK2 : (K : ℝ) < Real.logb 2 n + 1 := Nat.ceil_lt_add_one hlb
      have h := inv_sum_scales hd δ hδ r hsep I hcnt K
      simp only [Nat.sub_self, pow_zero, one_pow, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul, mul_one, pow_one] at h
      have hfrac : (n : ℝ) / 2 ^ K ≤ 1 := by
        rw [div_le_one (by positivity)]
        exact hK1
      have hlogb : Real.logb 2 n = Real.log n / Real.log 2 := rfl
      have hbound : 6 * (K : ℝ) + n / 2 ^ K ≤ 13 / Real.log 2 * Real.log n := by
        have h1 : 6 * (K : ℝ) ≤ 6 * (Real.log n / Real.log 2 + 1) := by
          rw [← hlogb]
          linarith
        have h2 : (1 : ℝ) ≤ Real.log n / Real.log 2 := by
          rw [le_div_iff₀ hlog2]
          linarith
        have h3 : 13 / Real.log 2 * Real.log n = 13 * (Real.log n / Real.log 2) := by ring
        rw [h3]
        linarith
      calc ∑ J ∈ Finset.univ.filter (fun J => J ≠ I), 1 / ‖r I - r J‖
          ≤ 1 / δ * (6 * (K : ℝ) + n / 2 ^ K) := h
        _ ≤ 1 / δ * (13 / Real.log 2 * Real.log n) :=
            mul_le_mul_of_nonneg_left hbound (by positivity)
        _ = 13 / (δ * Real.log 2) * Real.log n := by
            field_simp
  · -- d ≥ 2
    refine ⟨((6:ℝ) ^ d * 2 ^ (d - 1) + 1) / δ, by positivity, ?_⟩
    intro n hn r hsep hdim I
    have hcnt := count_E3 _ δ hδ r hsep hdim I
    have hdne : d ≠ 1 := by omega
    have hn0 : (0:ℝ) < n := by exact_mod_cast hn
    have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
    have hdpos : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
    set x : ℝ := (n : ℝ) ^ (1 / (d : ℝ)) with hx
    have hx1 : 1 ≤ x := Real.one_le_rpow hn1 (by positivity)
    have hx0 : 0 < x := by linarith
    have hxd : x ^ d = n := by
      rw [hx, ← Real.rpow_natCast, ← Real.rpow_mul hn0.le, one_div_mul_cancel hdpos.ne',
        Real.rpow_one]
    have hgd : gd d n = x ^ (d - 1) := by
      simp only [gd, hdne, if_false]
      rw [hx, ← Real.rpow_natCast, ← Real.rpow_mul hn0.le]
      congr 1
      rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
      field_simp
    rw [hgd]
    set K := ⌈Real.logb 2 x⌉₊ with hK
    have hlb : 0 ≤ Real.logb 2 x := Real.logb_nonneg (by norm_num) hx1
    have hK1 : x ≤ 2 ^ K := by
      have h1 : Real.logb 2 x ≤ K := Nat.le_ceil _
      have h2 : (2:ℝ) ^ (Real.logb 2 x) ≤ (2:ℝ) ^ (K : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) h1
      rwa [Real.rpow_logb (by norm_num) (by norm_num) hx0, Real.rpow_natCast] at h2
    have hK2 : (2:ℝ) ^ K < 2 * x := by
      have h1 : (K : ℝ) < Real.logb 2 x + 1 := Nat.ceil_lt_add_one hlb
      have h2 : (2:ℝ) ^ (K : ℝ) < (2:ℝ) ^ (Real.logb 2 x + 1) :=
        Real.rpow_lt_rpow_of_exponent_lt (by norm_num) h1
      rwa [Real.rpow_natCast, Real.rpow_add (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hx0,
        Real.rpow_one, mul_comm] at h2
    have h := inv_sum_scales hd δ hδ r hsep I hcnt K
    have hq : (2:ℝ) ≤ (2:ℝ) ^ (d - 1) := by
      have := pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) (show 1 ≤ d - 1 by omega)
      simpa using this
    have hgeom := geom_le_aux ((2:ℝ) ^ (d - 1)) hq K
    have hpowK : ((2:ℝ) ^ (d - 1)) ^ K ≤ 2 ^ (d - 1) * x ^ (d - 1) := by
      rw [← pow_mul, mul_comm, pow_mul, ← mul_pow]
      exact pow_le_pow_left₀ (by positivity) hK2.le _
    have hfrac : (n : ℝ) / 2 ^ K ≤ x ^ (d - 1) := by
      rw [div_le_iff₀ (by positivity), ← hxd]
      have e : x ^ d = x ^ (d - 1) * x := by
        rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ d)]
      rw [e]
      exact mul_le_mul_of_nonneg_left hK1 (by positivity)
    calc ∑ J ∈ Finset.univ.filter (fun J => J ≠ I), 1 / ‖r I - r J‖
        ≤ 1 / δ * ((6:ℝ) ^ d * ∑ k ∈ Finset.range K, ((2:ℝ) ^ (d - 1)) ^ k + n / 2 ^ K) := h
      _ ≤ 1 / δ * ((6:ℝ) ^ d * (2 ^ (d - 1) * x ^ (d - 1)) + x ^ (d - 1)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          have : (6:ℝ) ^ d * ∑ k ∈ Finset.range K, ((2:ℝ) ^ (d - 1)) ^ k ≤
              (6:ℝ) ^ d * (2 ^ (d - 1) * x ^ (d - 1)) :=
            mul_le_mul_of_nonneg_left (hgeom.trans hpowK) (by positivity)
          linarith
      _ = ((6:ℝ) ^ d * 2 ^ (d - 1) + 1) / δ * x ^ (d - 1) := by
          field_simp


private lemma gd_ge_log2 (d n : ℕ) (hd1 : 1 ≤ d) (hn1 : 1 ≤ n) (hn2 : d = 1 → 2 ≤ n) :
    Real.log 2 ≤ gd d n := by
  unfold gd
  split_ifs with h
  · have := hn2 h
    exact Real.log_le_log (by norm_num) (by exact_mod_cast this)
  · have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd1
    have h1 : (1:ℝ) ≤ (n:ℝ) ^ (((d:ℝ) - 1) / d) :=
      Real.one_le_rpow (by exact_mod_cast hn1) (div_nonneg (by linarith) (by linarith))
    have h2 : Real.log 2 < 1 := by
      have := Real.log_two_lt_d9
      linarith
    linarith

private lemma sum_inv_max (d : ℕ) (δ : ℝ) (hδ : 0 < δ) (C13 : ℝ)
    (h13 : ∀ (n : ℕ), 1 ≤ n → ∀ r : Fin n → E3, IsSeparated r δ → IsDimConfig d r →
      ∀ I : Fin n, ∑ J ∈ Finset.univ.filter (fun J => J ≠ I), 1 / ‖r I - r J‖ ≤ C13 * gd d n)
    (n : ℕ) (hn1 : 1 ≤ n) (r : Fin n → E3) (hsep : IsSeparated r δ) (hdim : IsDimConfig d r)
    (P : Fin n) :
    ∑ I : Fin n, 1 / max 1 ‖r I - r P‖ ≤ 1 + C13 * gd d n := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ P)]
  have hfirst : 1 / max 1 ‖r P - r P‖ = 1 := by simp
  rw [hfirst]
  have hset : Finset.univ.erase P = Finset.univ.filter (fun J => J ≠ P) := by
    ext J
    simp
  have hle : ∑ I ∈ Finset.univ.erase P, 1 / max 1 ‖r I - r P‖ ≤
      ∑ J ∈ Finset.univ.filter (fun J => J ≠ P), 1 / ‖r P - r J‖ := by
    rw [hset]
    apply Finset.sum_le_sum
    intro J hJ
    have hJne : J ≠ P := (Finset.mem_filter.mp hJ).2
    have hpos : 0 < ‖r P - r J‖ := lt_of_lt_of_le hδ (hsep P J (Ne.symm hJne))
    rw [norm_sub_rev (r J) (r P)]
    exact one_div_le_one_div_of_le hpos (le_max_right _ _)
  have h13' := h13 n hn1 r hsep hdim P
  linarith

private lemma exp_eq_integral (ζ : ℝ) (hζ : 0 < ζ) (c : ℝ) :
    Real.exp (-ζ * c) = ∫ s in Set.Ioi c, ζ * Real.exp (-ζ * s) := by
  rw [integral_const_mul, integral_exp_mul_Ioi (by linarith : -ζ < 0)]
  field_simp


private lemma gamma_int (a : ℝ) (ha : 0 < a) (d : ℕ) :
    ∫ s in Set.Ioi (0:ℝ), s ^ d * Real.exp (-(a * s)) = (1 / a) ^ (d + 1) * (Nat.factorial d : ℝ) := by
  have h1 : ∫ s in Set.Ioi (0:ℝ), s ^ d * Real.exp (-(a * s)) =
      ∫ s in Set.Ioi (0:ℝ), s ^ (((d : ℝ) + 1) - 1) * Real.exp (-(a * s)) := by
    refine setIntegral_congr_fun measurableSet_Ioi (fun y _ => ?_)
    simp only [add_sub_cancel_right, Real.rpow_natCast]
  rw [h1, Real.integral_rpow_mul_exp_neg_mul_Ioi (by positivity) ha, Real.Gamma_nat_eq_factorial,
    show ((d : ℝ) + 1) = ((d + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]



/-- Eq. (12) of Lemma 9 from an abstract counting bound. -/
private lemma part12_abs {X : Type*} [NormedAddCommGroup X] {d n : ℕ} (δ : ℝ) (hδ : 0 < δ)
    (r : Fin n → X) (hsep : ∀ I J, I ≠ J → δ ≤ ‖r I - r J‖) (I : Fin n)
    (hcount : ∀ s : ℝ, δ ≤ s →
      ((Finset.univ.filter (fun J => ‖r I - r J‖ ≤ s)).card : ℝ) ≤ (3 * s / δ) ^ d)
    (ζ : ℝ) (hζ : 0 < ζ) (r' : ℝ) :
    ∑ J ∈ Finset.univ.filter (fun J => J ≠ I ∧ r' ≤ ‖r I - r J‖), Real.exp (-ζ * ‖r I - r J‖) ≤
      2 * (Nat.factorial d : ℝ) * (6 / (δ * ζ)) ^ d * Real.exp (-ζ * r' / 2) := by
  set A := Finset.univ.filter (fun J => J ≠ I ∧ r' ≤ ‖r I - r J‖) with hA
  set g : ℝ → ℝ := fun s => ζ * Real.exp (-ζ * s) with hg
  have hg_int : IntegrableOn g (Set.Ioi 0) :=
    (integrableOn_exp_mul_Ioi (by linarith : -ζ < 0) 0).const_mul ζ
  have hterm : ∀ J ∈ A, Real.exp (-ζ * ‖r I - r J‖) =
      ∫ s in Set.Ioi 0, (Set.Ioi ‖r I - r J‖).indicator g s := by
    intro J _
    rw [setIntegral_indicator measurableSet_Ioi,
      Set.inter_eq_right.mpr (Set.Ioi_subset_Ioi (norm_nonneg _))]
    exact exp_eq_integral ζ hζ _
  rw [Finset.sum_congr rfl hterm, ← integral_finsetSum _ (fun J _ => hg_int.indicator measurableSet_Ioi)]
  set C : ℝ := ζ * Real.exp (-ζ * r' / 2) * (3 / δ) ^ d with hC
  have hgam := gamma_int (ζ / 2) (by positivity) d
  have hbound_int : IntegrableOn (fun s : ℝ => C * (s ^ d * Real.exp (-(ζ / 2 * s)))) (Set.Ioi 0) := by
    apply Integrable.const_mul
    apply Integrable.of_integral_ne_zero
    rw [hgam]
    positivity
  calc ∫ s in Set.Ioi 0, ∑ J ∈ A, (Set.Ioi ‖r I - r J‖).indicator g s
      ≤ ∫ s in Set.Ioi 0, C * (s ^ d * Real.exp (-(ζ / 2 * s))) := by
        apply setIntegral_mono_on
        · exact integrable_finsetSum _ (fun J _ => hg_int.indicator measurableSet_Ioi)
        · exact hbound_int
        · exact measurableSet_Ioi
        · intro s hs
          have hs0 : 0 < s := hs
          have hsum : ∑ J ∈ A, (Set.Ioi ‖r I - r J‖).indicator g s =
              ((A.filter (fun J => ‖r I - r J‖ < s)).card : ℝ) * g s := by
            simp only [Set.indicator_apply, Set.mem_Ioi]
            rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
          rw [hsum]
          by_cases hne : (A.filter (fun J => ‖r I - r J‖ < s)).Nonempty
          · obtain ⟨J₀, hJ₀⟩ := hne
            simp only [Finset.mem_filter, hA, Finset.mem_univ, true_and] at hJ₀
            have hδs : δ ≤ s := (hsep I J₀ (Ne.symm hJ₀.1.1)).trans hJ₀.2.le
            have hr's : r' < s := lt_of_le_of_lt hJ₀.1.2 hJ₀.2
            have hsub : A.filter (fun J => ‖r I - r J‖ < s) ⊆
                Finset.univ.filter (fun J => ‖r I - r J‖ ≤ s) := by
              intro J hJ
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hJ ⊢
              exact hJ.2.le
            have hcnt : ((A.filter (fun J => ‖r I - r J‖ < s)).card : ℝ) ≤ (3 * s / δ) ^ d := by
              have := Finset.card_le_card hsub
              have h' : ((A.filter (fun J => ‖r I - r J‖ < s)).card : ℝ) ≤
                  ((Finset.univ.filter (fun J => ‖r I - r J‖ ≤ s)).card : ℝ) := by
                exact_mod_cast this
              exact h'.trans (hcount s hδs)
            have hgs : g s ≤ ζ * Real.exp (-ζ * r' / 2) * Real.exp (-(ζ / 2 * s)) := by
              simp only [hg]
              rw [mul_assoc, ← Real.exp_add]
              apply mul_le_mul_of_nonneg_left _ hζ.le
              apply Real.exp_le_exp.mpr
              nlinarith
            have hg0 : 0 ≤ g s := by simp only [hg]; positivity
            calc ((A.filter (fun J => ‖r I - r J‖ < s)).card : ℝ) * g s
                ≤ (3 * s / δ) ^ d * (ζ * Real.exp (-ζ * r' / 2) * Real.exp (-(ζ / 2 * s))) :=
                  mul_le_mul hcnt hgs hg0 (by positivity)
              _ = C * (s ^ d * Real.exp (-(ζ / 2 * s))) := by
                  rw [hC, show 3 * s / δ = (3 / δ) * s by ring, mul_pow]
                  ring
          · rw [Finset.not_nonempty_iff_eq_empty] at hne
            rw [hne, Finset.card_empty, Nat.cast_zero, zero_mul]
            positivity
    _ = 2 * (Nat.factorial d : ℝ) * (6 / (δ * ζ)) ^ d * Real.exp (-ζ * r' / 2) := by
        rw [integral_const_mul, hgam, hC]
        have hζ' : ζ ≠ 0 := hζ.ne'
        have hδ' : δ ≠ 0 := hδ.ne'
        rw [pow_succ, div_pow, div_pow, div_pow, div_pow, one_pow, mul_pow]
        have h6 : (6:ℝ) ^ d = 2 ^ d * 3 ^ d := by rw [← mul_pow]; norm_num
        rw [h6]
        field_simp


private lemma sum_orb {n L : ℕ} (P : Fin n → Prop) [DecidablePred P] (φ : Fin n → ℝ) :
    ∑ q ∈ Finset.univ.filter (fun q : Fin n × Fin L => P q.1), φ q.1 =
      (L : ℝ) * ∑ Q ∈ Finset.univ.filter P, φ Q := by
  rw [Finset.sum_filter, Finset.sum_filter, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun Q _ => ?_)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

private lemma gd_mono (d n L : ℕ) (hn : 1 ≤ n) (hL : 1 ≤ L) :
    gd d n ≤ gd d ((n : ℝ) * (L : ℝ)) := by
  unfold gd
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hnL : (n:ℝ) ≤ (n : ℝ) * (L : ℝ) := by
    have : (1:ℝ) ≤ L := by exact_mod_cast hL
    nlinarith
  split_ifs with h
  · exact Real.log_le_log (by linarith) hnL
  · rcases Nat.eq_zero_or_pos d with h0 | hpos
    · subst h0; simp
    · have hd' : (1:ℝ) ≤ d := by exact_mod_cast hpos
      exact Real.rpow_le_rpow (by linarith) hnL (div_nonneg (by linarith) (by linarith))

private lemma gd_nonneg (d : ℕ) (x : ℝ) (hx : 1 ≤ x) : 0 ≤ gd d x := by
  unfold gd
  split_ifs
  · exact Real.log_nonneg hx
  · have : 0 ≤ x := by linarith
    positivity

/-- The exponential sum over nuclei beyond distance `r'` (Eq. (12) with `ζ/2`). -/
private lemma exp_sum_E3 (d : ℕ) (δ : ℝ) (hδ : 0 < δ) (ζ : ℝ) (hζ : 0 < ζ) {n : ℕ}
    (r : Fin n → E3) (hsep : IsSeparated r δ) (hdim : IsDimConfig d r) (P : Fin n) (r' : ℝ)
    (hr' : 0 ≤ r') :
    ∑ Q ∈ Finset.univ.filter (fun Q => r' < ‖r P - r Q‖), Real.exp (-(ζ / 2) * ‖r P - r Q‖) ≤
      2 * (Nat.factorial d : ℝ) * (6 / (δ * (ζ / 2))) ^ d * Real.exp (-ζ * r' / 4) := by
  have h12 := part12_abs δ hδ r hsep P (count_E3 d δ hδ r hsep hdim P) (ζ / 2) (by positivity) r'
  have hsub : Finset.univ.filter (fun Q => r' < ‖r P - r Q‖) ⊆
      Finset.univ.filter (fun Q => Q ≠ P ∧ r' ≤ ‖r P - r Q‖) := by
    intro Q hQ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hQ ⊢
    refine ⟨?_, hQ.le⟩
    intro h
    rw [h, sub_self, norm_zero] at hQ
    linarith
  have hexp : Real.exp (-(ζ / 2) * r' / 2) = Real.exp (-ζ * r' / 4) := by
    congr 1
    ring
  rw [← hexp]
  exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => (Real.exp_pos _).le)) h12

theorem solution (d : ℕ) (hd1 : 1 ≤ d) (hd3 : d ≤ 3) (L : ℕ) (hL : 1 ≤ L) (β ζ δ : ℝ)
    (hβ : 0 < β) (hζ : 0 < ζ) (hδ : 0 < δ) (Zmax : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (n : ℕ) (r : Fin n → E3) (Z : Fin n → ℕ) (χ : Fin n × Fin L → E3 → ℝ),
        IsSeparated r δ → IsDimConfig d r →
        (∀ I, 1 ≤ Z I ∧ Z I ≤ Zmax) →
        (∀ p, MemLp (χ p) 2) → (∀ p, ∫ x, χ p x ^ 2 = 1) →
        (∀ I i, HasDecay (χ (I, i)) (r I) β ζ) →
        ∀ r' : ℝ, 0 ≤ r' → ∀ p : Fin n × Fin L,
          (∑ q ∈ Finset.univ.filter (fun q : Fin n × Fin L => r' < ‖r p.1 - r q.1‖),
              |oneElectron r Z χ p q| ≤
            C * Real.exp (-ζ * r' / 4) * gd d (n * L)) ∧
          (∑ q ∈ Finset.univ.filter (fun q : Fin n × Fin L => r' < ‖r p.1 - r q.1‖),
            ∑ s ∈ (Finset.univ : Finset (Fin n × Fin L)),
              ∑ t ∈ Finset.univ.filter (fun t : Fin n × Fin L => r' < ‖r s.1 - r t.1‖),
                |twoElectron χ p q s t| ≤
            C * Real.exp (-ζ * r' / 2) * gd d (n * L)) := by
  obtain ⟨c₁, c₂, hc₁, hc₂, h10⟩ := lemma_10 d hd1 hd3 L hL β ζ δ hβ hζ hδ Zmax
  obtain ⟨C13, hC13, h13⟩ := part13 d hd1 δ hδ
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hB0 : 0 < 2 * (Nat.factorial d : ℝ) * (6 / (δ * (ζ / 2))) ^ d := by positivity
  set B := 2 * (Nat.factorial d : ℝ) * (6 / (δ * (ζ / 2))) ^ d with hB
  have hL0 : (0:ℝ) < L := by exact_mod_cast hL
  set C₁ := (L : ℝ) * c₁ * B with hC₁
  set C₂ := c₂ * (L : ℝ) ^ 3 * B ^ 2 * (1 / Real.log 2 + C13) with hC₂
  have hC₁0 : 0 < C₁ := by positivity
  have hC₂0 : 0 < C₂ := by positivity
  refine ⟨C₁ + C₂, by positivity, ?_⟩
  intro n r Z χ hsep hdim hZ hL2 hnorm hdec r' hr' p
  have hn1 : 1 ≤ n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; exact Fin.elim0 p.1
    · exact h
  have hnL1 : (1:ℝ) ≤ (n : ℝ) * (L : ℝ) := by
    have h1 : (1:ℝ) ≤ n := by exact_mod_cast hn1
    have h2 : (1:ℝ) ≤ L := by exact_mod_cast hL
    nlinarith
  have hgnn := gd_nonneg d ((n : ℝ) * (L : ℝ)) hnL1
  set E4 := Real.exp (-ζ * r' / 4) with hE4
  have hE40 : 0 < E4 := Real.exp_pos _
  by_cases hn : 2 ≤ n
  swap
  · -- one nucleus: the filters are empty
    have hn' : n = 1 := by omega
    subst hn'
    have hempty : ∀ (u : Fin 1 × Fin L) (v : Fin 1 × Fin L), ¬ (r' < ‖r u.1 - r v.1‖) := by
      intro u v
      rw [Subsingleton.elim u.1 v.1, sub_self, norm_zero]
      linarith
    have he1 : Finset.univ.filter (fun q : Fin 1 × Fin L => r' < ‖r p.1 - r q.1‖) = ∅ := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      exact hempty p q
    rw [he1, Finset.sum_empty, Finset.sum_empty]
    constructor <;> exact mul_nonneg (by positivity) hgnn
  have hglog : Real.log 2 ≤ gd d (n * L) := by
    unfold gd
    split_ifs with h
    · apply Real.log_le_log (by norm_num)
      have : (2:ℝ) ≤ n := by exact_mod_cast hn
      have hL' : (1:ℝ) ≤ L := by exact_mod_cast hL
      nlinarith
    · have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd1
      have h1 : (1:ℝ) ≤ ((n : ℝ) * (L : ℝ)) ^ (((d:ℝ) - 1) / d) :=
        Real.one_le_rpow hnL1 (div_nonneg (by linarith) (by linarith))
      have h2 : Real.log 2 < 1 := by
        have := Real.log_two_lt_d9
        linarith
      linarith
  have hgmono := gd_mono d n L hn1 hL
  have hgn0 := gd_nonneg d n (by exact_mod_cast hn1)
  obtain ⟨hone, htwo⟩ := h10 n r Z χ hsep hdim hZ hL2 hnorm hdec
  have hsumI := sum_inv_max d δ hδ C13 h13 n hn1 r hsep hdim p.1
  -- the orbital-level exponential sums
  have horb : ∀ P : Fin n, ∑ q ∈ Finset.univ.filter (fun q : Fin n × Fin L => r' < ‖r P - r q.1‖),
      Real.exp (-(ζ / 2) * ‖r P - r q.1‖) ≤ (L : ℝ) * B * E4 := by
    intro P
    rw [sum_orb (L := L) (fun Q => r' < ‖r P - r Q‖) (fun Q => Real.exp (-(ζ / 2) * ‖r P - r Q‖))]
    have := exp_sum_E3 d δ hδ ζ hζ r hsep hdim P r' hr'
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left this hL0.le
  constructor
  · -- one-electron
    calc ∑ q ∈ Finset.univ.filter (fun q : Fin n × Fin L => r' < ‖r p.1 - r q.1‖),
          |oneElectron r Z χ p q|
        ≤ ∑ q ∈ Finset.univ.filter (fun q : Fin n × Fin L => r' < ‖r p.1 - r q.1‖),
            c₁ * gd d n * Real.exp (-(ζ / 2) * ‖r p.1 - r q.1‖) := by
          apply Finset.sum_le_sum
          intro q _
          have := hone p q (fun _ => hn)
          linarith
      _ = c₁ * gd d n * ∑ q ∈ Finset.univ.filter (fun q : Fin n × Fin L => r' < ‖r p.1 - r q.1‖),
            Real.exp (-(ζ / 2) * ‖r p.1 - r q.1‖) := by rw [Finset.mul_sum]
      _ ≤ c₁ * gd d n * ((L : ℝ) * B * E4) :=
          mul_le_mul_of_nonneg_left (horb p.1) (by positivity)
      _ ≤ c₁ * gd d (n * L) * ((L : ℝ) * B * E4) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact mul_le_mul_of_nonneg_left hgmono hc₁.le
      _ = C₁ * E4 * gd d (n * L) := by rw [hC₁]; ring
      _ ≤ (C₁ + C₂) * E4 * gd d (n * L) := by
          apply mul_le_mul_of_nonneg_right _ hgnn
          apply mul_le_mul_of_nonneg_right _ hE40.le
          linarith
  · -- two-electron
    have hinner : ∀ q s : Fin n × Fin L,
        ∑ t ∈ Finset.univ.filter (fun t : Fin n × Fin L => r' < ‖r s.1 - r t.1‖),
          |twoElectron χ p q s t| ≤
        c₂ * Real.exp (-(ζ / 2) * ‖r p.1 - r q.1‖) * (1 / max 1 ‖r s.1 - r p.1‖) *
          ((L : ℝ) * B * E4) := by
      intro q s
      calc ∑ t ∈ Finset.univ.filter (fun t : Fin n × Fin L => r' < ‖r s.1 - r t.1‖),
            |twoElectron χ p q s t|
          ≤ ∑ t ∈ Finset.univ.filter (fun t : Fin n × Fin L => r' < ‖r s.1 - r t.1‖),
              c₂ * Real.exp (-(ζ / 2) * ‖r p.1 - r q.1‖) * (1 / max 1 ‖r s.1 - r p.1‖) *
                Real.exp (-(ζ / 2) * ‖r s.1 - r t.1‖) := by
            apply Finset.sum_le_sum
            intro t _
            have h := htwo p q s t
            have hM : ‖r s.1 - r p.1‖ ≤ maxPairDist r p.1 q.1 s.1 t.1 := by
              unfold maxPairDist
              rw [norm_sub_rev]
              exact le_trans (le_max_left _ _) (le_max_left _ _)
            have hinv : 1 / max 1 (maxPairDist r p.1 q.1 s.1 t.1) ≤ 1 / max 1 ‖r s.1 - r p.1‖ :=
              one_div_le_one_div_of_le (by positivity) (max_le_max le_rfl hM)
            have hexp : Real.exp (-(ζ / 2) * (‖r p.1 - r q.1‖ + ‖r s.1 - r t.1‖)) =
                Real.exp (-(ζ / 2) * ‖r p.1 - r q.1‖) * Real.exp (-(ζ / 2) * ‖r s.1 - r t.1‖) := by
              rw [← Real.exp_add]
              congr 1
              ring
            rw [hexp] at h
            calc |twoElectron χ p q s t|
                ≤ c₂ * (1 / max 1 (maxPairDist r p.1 q.1 s.1 t.1)) *
                    (Real.exp (-(ζ / 2) * ‖r p.1 - r q.1‖) *
                      Real.exp (-(ζ / 2) * ‖r s.1 - r t.1‖)) := h
              _ ≤ c₂ * (1 / max 1 ‖r s.1 - r p.1‖) *
                    (Real.exp (-(ζ / 2) * ‖r p.1 - r q.1‖) *
                      Real.exp (-(ζ / 2) * ‖r s.1 - r t.1‖)) := by
                  apply mul_le_mul_of_nonneg_right _ (by positivity)
                  exact mul_le_mul_of_nonneg_left hinv hc₂.le
              _ = _ := by ring
        _ = c₂ * Real.exp (-(ζ / 2) * ‖r p.1 - r q.1‖) * (1 / max 1 ‖r s.1 - r p.1‖) *
              ∑ t ∈ Finset.univ.filter (fun t : Fin n × Fin L => r' < ‖r s.1 - r t.1‖),
                Real.exp (-(ζ / 2) * ‖r s.1 - r t.1‖) := by rw [Finset.mul_sum]
        _ ≤ _ := mul_le_mul_of_nonneg_left (horb s.1) (by positivity)
    have hmid : ∀ q : Fin n × Fin L,
        ∑ s ∈ (Finset.univ : Finset (Fin n × Fin L)),
          ∑ t ∈ Finset.univ.filter (fun t : Fin n × Fin L => r' < ‖r s.1 - r t.1‖),
            |twoElectron χ p q s t| ≤
        c₂ * Real.exp (-(ζ / 2) * ‖r p.1 - r q.1‖) * ((L : ℝ) * B * E4) *
          ((L : ℝ) * (1 + C13 * gd d n)) := by
      intro q
      calc ∑ s ∈ (Finset.univ : Finset (Fin n × Fin L)),
            ∑ t ∈ Finset.univ.filter (fun t : Fin n × Fin L => r' < ‖r s.1 - r t.1‖),
              |twoElectron χ p q s t|
          ≤ ∑ s : Fin n × Fin L, c₂ * Real.exp (-(ζ / 2) * ‖r p.1 - r q.1‖) *
              ((L : ℝ) * B * E4) * (1 / max 1 ‖r s.1 - r p.1‖) := by
            apply Finset.sum_le_sum
            intro s _
            have := hinner q s
            linarith
        _ = c₂ * Real.exp (-(ζ / 2) * ‖r p.1 - r q.1‖) * ((L : ℝ) * B * E4) *
              ((L : ℝ) * ∑ I : Fin n, 1 / max 1 ‖r I - r p.1‖) := by
            rw [← Finset.mul_sum, Fintype.sum_prod_type]
            congr 1
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun I _ => ?_)
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ _ := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact mul_le_mul_of_nonneg_left hsumI hL0.le
    calc ∑ q ∈ Finset.univ.filter (fun q : Fin n × Fin L => r' < ‖r p.1 - r q.1‖),
          ∑ s ∈ (Finset.univ : Finset (Fin n × Fin L)),
            ∑ t ∈ Finset.univ.filter (fun t : Fin n × Fin L => r' < ‖r s.1 - r t.1‖),
              |twoElectron χ p q s t|
        ≤ ∑ q ∈ Finset.univ.filter (fun q : Fin n × Fin L => r' < ‖r p.1 - r q.1‖),
            (c₂ * ((L : ℝ) * B * E4) * ((L : ℝ) * (1 + C13 * gd d n))) *
              Real.exp (-(ζ / 2) * ‖r p.1 - r q.1‖) := by
          apply Finset.sum_le_sum
          intro q _
          have := hmid q
          linarith
      _ = (c₂ * ((L : ℝ) * B * E4) * ((L : ℝ) * (1 + C13 * gd d n))) *
            ∑ q ∈ Finset.univ.filter (fun q : Fin n × Fin L => r' < ‖r p.1 - r q.1‖),
              Real.exp (-(ζ / 2) * ‖r p.1 - r q.1‖) := by rw [Finset.mul_sum]
      _ ≤ (c₂ * ((L : ℝ) * B * E4) * ((L : ℝ) * (1 + C13 * gd d n))) * ((L : ℝ) * B * E4) :=
          mul_le_mul_of_nonneg_left (horb p.1) (by positivity)
      _ = c₂ * (L : ℝ) ^ 3 * B ^ 2 * (E4 * E4) * (1 + C13 * gd d n) := by ring
      _ ≤ c₂ * (L : ℝ) ^ 3 * B ^ 2 * Real.exp (-ζ * r' / 2) *
            ((1 / Real.log 2 + C13) * gd d (n * L)) := by
          have hEE : E4 * E4 = Real.exp (-ζ * r' / 2) := by
            rw [hE4, ← Real.exp_add]
            congr 1
            ring
          rw [hEE]
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          have h1 : (1:ℝ) ≤ 1 / Real.log 2 * gd d (n * L) := by
            rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hlog2]
            linarith
          have h2 : C13 * gd d n ≤ C13 * gd d (n * L) := mul_le_mul_of_nonneg_left hgmono hC13.le
          nlinarith
      _ = C₂ * Real.exp (-ζ * r' / 2) * gd d (n * L) := by rw [hC₂]; ring
      _ ≤ (C₁ + C₂) * Real.exp (-ζ * r' / 2) * gd d (n * L) := by
          apply mul_le_mul_of_nonneg_right _ hgnn
          apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
          linarith
