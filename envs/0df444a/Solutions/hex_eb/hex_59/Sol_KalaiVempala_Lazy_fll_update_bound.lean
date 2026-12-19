-- Prove2me | solution 1 for KalaiVempala.Lazy.fll_update_bound
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-19T01:50:24.002618+00:00
-- url     : https://prove2.me/submissions/7cbf61cc-2959-4773-8910-0d9d2581f24b

import Mathlib
import Definitions.hex_71.hex_db.Def_OracleRO_ApproxFPL_FPL
import Definitions.hex_06.hex_0b.Def_KalaiVempala_Lazy_Setting

set_option autoImplicit false
open MeasureTheory Set

namespace KVLz

lemma bad_sub (ε : ℝ) (hε : 0 < ε) (x v : ℝ) (hv0 : 0 ≤ v) (hv1 : v < ε⁻¹) :
    {p : ℝ | p ∈ Icc 0 ε⁻¹ ∧ ⌈ε * (x - p)⌉ ≠ ⌈ε * (x + v - p)⌉} ⊆
      Ico 0 (ε⁻¹ * ((ε * x - ⌈ε * x⌉) + ε * v)) ∪
      Ico (ε⁻¹ * ((ε * x - ⌈ε * x⌉) + 1))
          (ε⁻¹ * min 1 ((ε * x - ⌈ε * x⌉) + 1 + ε * v)) ∪ {ε⁻¹} := by
  intro p ⟨⟨hp0, hp1⟩, hne⟩
  rcases hp1.eq_or_lt with h | h
  · right; exact h
  left
  set m1 : ℤ := ⌈ε * x⌉ with hm1
  set m : ℤ := ⌈ε * (x - p)⌉ with hm
  have hf1 : ε * x - m1 ≤ 0 := by have := Int.le_ceil (ε * x); linarith
  have hf2 : -1 < ε * x - m1 := by have := Int.ceil_lt_add_one (ε * x); linarith
  have hεp : ε * p < 1 := by
    have := mul_lt_mul_of_pos_left h hε; rwa [mul_inv_cancel₀ hε.ne'] at this
  have hεp0 : 0 ≤ ε * p := by positivity
  have hεv : ε * v < 1 := by
    have := mul_lt_mul_of_pos_left hv1 hε; rwa [mul_inv_cancel₀ hε.ne'] at this
  have hεv0 : 0 ≤ ε * v := by positivity
  have hmono : ⌈ε * (x - p)⌉ ≤ ⌈ε * (x + v - p)⌉ := by
    apply Int.ceil_le_ceil; nlinarith
  have hlt : m < ⌈ε * (x + v - p)⌉ := lt_of_le_of_ne hmono hne
  have h1 : ε * (x - p) ≤ m := Int.le_ceil _
  have h2 : (m : ℝ) < ε * (x + v - p) := by
    have := (Int.lt_ceil).1 hlt; exact this
  -- j = m1 - m
  have hj1 : (m1 - m : ℤ) ≤ 1 := by
    by_contra hc
    have : (2:ℤ) ≤ m1 - m := by omega
    have : (2:ℝ) ≤ (m1:ℝ) - m := by exact_mod_cast this
    nlinarith
  have hj2 : (0:ℤ) ≤ m1 - m := by
    by_contra hc
    have : m1 - m ≤ -1 := by omega
    have : ((m1:ℝ) - m) ≤ -1 := by exact_mod_cast this
    nlinarith
  have hcase : m1 - m = 0 ∨ m1 - m = 1 := by omega
  rcases hcase with hc | hc
  · left
    have : (m1:ℝ) = m := by exact_mod_cast (by omega : m1 = m)
    refine ⟨hp0, ?_⟩
    rw [← div_eq_inv_mul, lt_div_iff₀ hε]
    nlinarith
  · right
    have : (m1:ℝ) = m + 1 := by exact_mod_cast (by omega : m1 = m + 1)
    constructor
    · rw [← div_eq_inv_mul, div_le_iff₀ hε]; nlinarith
    · rw [← div_eq_inv_mul, lt_div_iff₀ hε]
      exact lt_min (by nlinarith) (by nlinarith)

lemma bad_vol_nonneg (ε : ℝ) (hε : 0 < ε) (x v : ℝ) (hv0 : 0 ≤ v) :
    volume {p : ℝ | p ∈ Icc 0 ε⁻¹ ∧ ⌈ε * (x - p)⌉ ≠ ⌈ε * (x + v - p)⌉} ≤ ENNReal.ofReal v := by
  by_cases hv1 : ε⁻¹ ≤ v
  · calc _ ≤ volume (Icc (0:ℝ) ε⁻¹) := measure_mono (fun p hp => hp.1)
      _ = ENNReal.ofReal ε⁻¹ := by simp
      _ ≤ _ := ENNReal.ofReal_le_ofReal hv1
  push_neg at hv1
  refine (measure_mono (bad_sub ε hε x v hv0 hv1)).trans ?_
  refine (measure_union_le _ _).trans ?_
  rw [measure_singleton, add_zero]
  refine (measure_union_le _ _).trans ?_
  rw [Real.volume_Ico, Real.volume_Ico]
  set f : ℝ := ε * x - ⌈ε * x⌉ with hf
  have hf1 : f ≤ 0 := by have := Int.le_ceil (ε * x); linarith
  have hf2 : -1 < f := by have := Int.ceil_lt_add_one (ε * x); linarith
  have hεv : ε * v < 1 := by
    have := mul_lt_mul_of_pos_left hv1 hε; rwa [mul_inv_cancel₀ hε.ne'] at this
  have hεv0 : 0 ≤ ε * v := by positivity
  have hB : 0 ≤ ε⁻¹ * min 1 (f + 1 + ε * v) - ε⁻¹ * (f + 1) := by
    have : f + 1 ≤ min 1 (f + 1 + ε * v) := le_min (by linarith) (by linarith)
    have := mul_le_mul_of_nonneg_left this (inv_nonneg.2 hε.le); linarith
  have hεinv : ε⁻¹ * (ε * v) = v := by field_simp
  by_cases hA : 0 ≤ ε⁻¹ * (f + ε * v) - 0
  · rw [← ENNReal.ofReal_add hA hB]
    apply ENNReal.ofReal_le_ofReal
    have : ε⁻¹ * min 1 (f + 1 + ε * v) ≤ ε⁻¹ * 1 :=
      mul_le_mul_of_nonneg_left (min_le_left _ _) (inv_nonneg.2 hε.le)
    nlinarith
  · rw [ENNReal.ofReal_of_nonpos (not_le.1 hA).le, zero_add]
    apply ENNReal.ofReal_le_ofReal
    have : ε⁻¹ * min 1 (f + 1 + ε * v) ≤ ε⁻¹ * (f + 1 + ε * v) :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) (inv_nonneg.2 hε.le)
    nlinarith

lemma bad_vol (ε : ℝ) (hε : 0 < ε) (x v : ℝ) :
    volume {p : ℝ | p ∈ Icc 0 ε⁻¹ ∧ ⌈ε * (x - p)⌉ ≠ ⌈ε * (x + v - p)⌉} ≤ ENNReal.ofReal |v| := by
  rcases le_total 0 v with hv | hv
  · rw [abs_of_nonneg hv]; exact bad_vol_nonneg ε hε x v hv
  · rw [abs_of_nonpos hv]
    have := bad_vol_nonneg ε hε (x + v) (-v) (by linarith)
    refine le_trans (le_of_eq ?_) this
    congr 1; ext p; simp only [mem_ofPred_eq]
    rw [show x + v + -v - p = x - p by ring, ne_comm]


open OracleRO.ApproxFPL

lemma term_bound {n : ℕ} (ε : ℝ) (hε : 0 < ε) (x v : Fin n → ℝ) (i : Fin n) :
    (volume (Icc (0 : Fin n → ℝ) (fun _ => ε⁻¹)))⁻¹ *
      volume (Set.pi univ (Function.update (fun _ : Fin n => Icc (0:ℝ) ε⁻¹) i
        {p : ℝ | p ∈ Icc 0 ε⁻¹ ∧ ⌈ε * (x i - p)⌉ ≠ ⌈ε * (x i + v i - p)⌉}))
      ≤ ENNReal.ofReal (ε * |v i|) := by
  have hc : volume (Icc (0 : Fin n → ℝ) (fun _ => ε⁻¹)) = ENNReal.ofReal ε⁻¹ ^ n := by
    rw [Real.volume_Icc_pi]; simp
  have hu : ∀ j, volume (Function.update (fun _ : Fin n => Icc (0:ℝ) ε⁻¹) i
        {p : ℝ | p ∈ Icc 0 ε⁻¹ ∧ ⌈ε * (x i - p)⌉ ≠ ⌈ε * (x i + v i - p)⌉} j) =
      Function.update (fun _ : Fin n => ENNReal.ofReal ε⁻¹) i (volume
        {p : ℝ | p ∈ Icc 0 ε⁻¹ ∧ ⌈ε * (x i - p)⌉ ≠ ⌈ε * (x i + v i - p)⌉}) j := by
    intro j
    by_cases hj : j = i
    · subst hj; simp
    · simp [Function.update_of_ne hj]
  rw [hc, volume_pi_pi, Finset.prod_congr rfl (fun j _ => hu j),
    Finset.prod_update_of_mem (Finset.mem_univ i)]
  simp only [Finset.prod_const]
  have hcard : (Finset.univ \ {i} : Finset (Fin n)).card = n - 1 := by
    rw [Finset.card_sdiff_of_subset (by simp)]; simp
  rw [hcard]
  have hn : n = (n - 1) + 1 := by have := i.pos; omega
  have hp0 : ENNReal.ofReal ε⁻¹ ≠ 0 := by simp [hε]
  have hpt : ENNReal.ofReal ε⁻¹ ≠ ⊤ := ENNReal.ofReal_ne_top
  have key := bad_vol ε hε (x i) (v i)
  calc (ENNReal.ofReal ε⁻¹ ^ n)⁻¹ * (volume {p : ℝ | p ∈ Icc 0 ε⁻¹ ∧ ⌈ε * (x i - p)⌉ ≠ ⌈ε * (x i + v i - p)⌉} * ENNReal.ofReal ε⁻¹ ^ (n - 1))
      ≤ (ENNReal.ofReal ε⁻¹ ^ n)⁻¹ * (ENNReal.ofReal |v i| * ENNReal.ofReal ε⁻¹ ^ (n - 1)) := by
        gcongr
    _ = ENNReal.ofReal (ε * |v i|) := by
        have hpow : ENNReal.ofReal ε⁻¹ ^ n = ENNReal.ofReal ε⁻¹ ^ (n - 1) * ENNReal.ofReal ε⁻¹ := by
          rw [← pow_succ]; congr 1
        have h1 : ENNReal.ofReal ε⁻¹ ^ (n - 1) ≠ 0 := pow_ne_zero _ hp0
        have h2 : ENNReal.ofReal ε⁻¹ ^ (n - 1) ≠ ⊤ := ENNReal.pow_ne_top hpt
        rw [hpow, ENNReal.mul_inv (Or.inr hpt) (Or.inl h2)]
        calc _ = ENNReal.ofReal |v i| * (ENNReal.ofReal ε⁻¹)⁻¹ * ((ENNReal.ofReal ε⁻¹ ^ (n - 1))⁻¹ * ENNReal.ofReal ε⁻¹ ^ (n - 1)) := by ring
          _ = ENNReal.ofReal |v i| * (ENNReal.ofReal ε⁻¹)⁻¹ := by
              rw [ENNReal.inv_mul_cancel h1 h2, mul_one]
          _ = _ := by
              rw [← ENNReal.ofReal_inv_of_pos (by positivity), inv_inv, ← ENNReal.ofReal_mul (abs_nonneg _), mul_comm]

end KVLz

namespace KalaiVempala.Lazy
open OracleRO.ApproxFPL

theorem main {n : ℕ} (ε : ℝ) (hε : 0 < ε) (x v : Fin n → ℝ) :
    perturbLaw n ε {p | fllGridPoint ε x p ≠ fllGridPoint ε (x + v) p} ≤
      ENNReal.ofReal (ε * ∑ i, |v i|) := by
  unfold perturbLaw
  rw [ProbabilityTheory.cond_apply measurableSet_Icc]
  have hsub : (Icc (0 : Fin n → ℝ) (fun _ => ε⁻¹)) ∩ {p | fllGridPoint ε x p ≠ fllGridPoint ε (x + v) p} ⊆
      ⋃ i : Fin n, Set.pi univ (Function.update (fun _ : Fin n => Icc (0:ℝ) ε⁻¹) i
        {p : ℝ | p ∈ Icc 0 ε⁻¹ ∧ ⌈ε * (x i - p)⌉ ≠ ⌈ε * (x i + v i - p)⌉}) := by
    rintro p ⟨hp, hne⟩
    have hne' : ∃ i, ⌈ε * (x i - p i)⌉ ≠ ⌈ε * (x i + v i - p i)⌉ := by
      by_contra hcon
      push_neg at hcon
      apply hne
      funext i
      simp only [fllGridPoint, Pi.add_apply]
      rw [hcon i]
    obtain ⟨i, hi⟩ := hne'
    rw [mem_iUnion]
    refine ⟨i, ?_⟩
    rw [mem_univ_pi]
    intro j
    by_cases hj : j = i
    · subst hj
      simp only [Function.update_self]
      exact ⟨⟨hp.1 j, hp.2 j⟩, hi⟩
    · simp only [Function.update_of_ne hj]
      exact ⟨hp.1 j, hp.2 j⟩
  calc _ ≤ (volume (Icc (0 : Fin n → ℝ) (fun _ => ε⁻¹)))⁻¹ * volume (⋃ i : Fin n, Set.pi univ (Function.update (fun _ : Fin n => Icc (0:ℝ) ε⁻¹) i
        {p : ℝ | p ∈ Icc 0 ε⁻¹ ∧ ⌈ε * (x i - p)⌉ ≠ ⌈ε * (x i + v i - p)⌉})) := by
        gcongr
    _ ≤ (volume (Icc (0 : Fin n → ℝ) (fun _ => ε⁻¹)))⁻¹ * ∑ i : Fin n, volume (Set.pi univ (Function.update (fun _ : Fin n => Icc (0:ℝ) ε⁻¹) i
        {p : ℝ | p ∈ Icc 0 ε⁻¹ ∧ ⌈ε * (x i - p)⌉ ≠ ⌈ε * (x i + v i - p)⌉})) := by
        gcongr; exact measure_iUnion_fintype_le _ _
    _ = ∑ i : Fin n, (volume (Icc (0 : Fin n → ℝ) (fun _ => ε⁻¹)))⁻¹ * volume (Set.pi univ (Function.update (fun _ : Fin n => Icc (0:ℝ) ε⁻¹) i
        {p : ℝ | p ∈ Icc 0 ε⁻¹ ∧ ⌈ε * (x i - p)⌉ ≠ ⌈ε * (x i + v i - p)⌉})) := by
        rw [Finset.mul_sum]
    _ ≤ ∑ i : Fin n, ENNReal.ofReal (ε * |v i|) := Finset.sum_le_sum (fun i _ => KVLz.term_bound ε hε x v i)
    _ = _ := by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => by positivity), Finset.mul_sum]

end KalaiVempala.Lazy

open MeasureTheory OracleRO.ApproxFPL

theorem solution {n : ℕ} (ε : ℝ) (hε : 0 < ε) (x v : Fin n → ℝ) :
    OracleRO.ApproxFPL.perturbLaw n ε {p | KalaiVempala.Lazy.fllGridPoint ε x p ≠ KalaiVempala.Lazy.fllGridPoint ε (x + v) p} ≤
      ENNReal.ofReal (ε * ∑ i, |v i|) :=
  KalaiVempala.Lazy.main ε hε x v
