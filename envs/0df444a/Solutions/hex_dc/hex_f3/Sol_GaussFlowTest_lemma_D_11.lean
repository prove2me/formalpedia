-- Prove2me | solution 1 for GaussFlowTest.lemma_D_11
-- status  : ACCEPTED   (prove)
-- author  : @Senrui Chen
-- created : 2026-12-13T21:16:15.082932+00:00
-- url     : https://prove2.me/submissions/a318a402-3837-418f-9957-260dd01a1286

import Mathlib
import Definitions.hex_e3.hex_c6.Def_GaussFlowTest_Basic
open GaussFlowTest

namespace D11

set_option maxHeartbeats 600000

-- Increasing q adds q x² (1-x)^(q-1) to the binomial tail.
-- The two estimates follow by bounding each power between (1-x)^(q-2) and 1.
private lemma tail_bounds (q : ℕ) (hq : 2 ≤ q) (x : ℝ) (hx : 0 ≤ x) (hy : x ≤ 1) :
    (q : ℝ) * (q - 1) / 2 * x ^ 2 * (1 - x) ^ (q - 2) ≤ wNormSq q x ∧
    wNormSq q x ≤ (q : ℝ) * (q - 1) / 2 * x ^ 2 := by
  induction q, hq using Nat.le_induction with
  | base =>
    norm_num [wNormSq]
    constructor <;> exact le_of_eq (by ring)
  | succ q hq ih =>
    have hqr : (2 : ℝ) ≤ q := by exact_mod_cast hq
    have hq1 : 0 ≤ (q : ℝ) - 1 := by linarith
    have hy₀ : 0 ≤ 1 - x := by linarith
    have hy₁ : 1 - x ≤ 1 := by linarith
    have hrec : wNormSq (q + 1) x =
        wNormSq q x + q * x ^ 2 * (1 - x) ^ (q - 1) := by
      unfold wNormSq
      rw [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, pow_succ,
        show (1 - x) ^ q = (1 - x) ^ (q - 1) * (1 - x) by
          rw [← pow_succ, Nat.sub_add_cancel (by omega)]]
      ring
    rw [hrec, Nat.cast_add, Nat.cast_one, show q + 1 - 2 = q - 1 by omega]
    constructor
    · have hb : (q : ℝ) * (q - 1) / 2 * x ^ 2 * (1 - x) ^ (q - 1) ≤ wNormSq q x :=
        le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hy₀ hy₁
          (show q - 2 ≤ q - 1 by omega)) (by positivity)) ih.1
      linarith only [hb]
    · have hb := mul_le_mul_of_nonneg_left (pow_le_one₀ (n := q - 1) hy₀ hy₁)
        (show 0 ≤ (q : ℝ) * x ^ 2 by positivity)
      linarith only [hb, ih.2]

private lemma in_range {q : ℕ} (hq : 12 ≤ q) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) (1 / (3 * q))) :
    (q : ℝ) * x ≤ 1 / 3 ∧ x < 1 := by
  have hqr : (12 : ℝ) ≤ q := by exact_mod_cast hq
  have hxq := (le_div_iff₀ (show 0 < 3 * (q : ℝ) by linarith)).mp hx.2
  constructor
  · linarith
  · nlinarith [hx.1]

-- Move the constants inside the roots so their radicands are polynomials in x.
noncomputable def signal (q : ℕ) (x : ℝ) : ℝ :=
  (q - 3 : ℝ) * x * (1 - x) ^ (q - 1)

noncomputable def noise (q : ℕ) (x : ℝ) : ℝ :=
  3 / (q : ℝ) * wNormSq q x

noncomputable def gap (q : ℕ) (x : ℝ) : ℝ :=
  Real.sqrt (signal q x) - Real.sqrt (noise q x)

private lemma hql_eq {q : ℕ} (hq : 12 ≤ q) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) (1 / (3 * q))) :
    hql q ((q : ℝ) - 3) x = (max (gap q x) 0) ^ 2 := by
  have hqr : (12 : ℝ) ≤ q := by exact_mod_cast hq
  have hq₀ : 0 < (q : ℝ) := by linarith
  have hq₃ : 0 ≤ (q : ℝ) - 3 := by linarith
  have hx₀ := hx.1
  have hy := sub_nonneg.mpr (in_range hq hx).2.le
  have hp : Real.sqrt ((1 - x) ^ (q - 1)) = Real.sqrt (1 - x) ^ (q - 1) := by
    rw [← Real.sqrt_sq (show 0 ≤ Real.sqrt (1 - x) ^ (q - 1) by positivity),
      ← pow_mul, mul_comm (q - 1), pow_mul, Real.sq_sqrt hy]
  have hc : (1 : ℝ) - (q - 3 : ℝ) / q = 3 / q := by field_simp; ring
  unfold hql gap noise signal
  rw [hc, Real.sqrt_mul (show 0 ≤ 3 / (q : ℝ) by positivity),
    Real.sqrt_mul (mul_nonneg hq₃ hx₀), Real.sqrt_mul hq₃, hp]

private lemma signal_deriv {q : ℕ} (hq : 12 ≤ q) (x : ℝ) :
    HasDerivAt (signal q)
      (((q : ℝ) - 3) * (1 - q * x) * (1 - x) ^ (q - 2)) x := by
  have hid := hasDerivAt_id' x
  have hp := (hid.const_sub 1).fun_pow (q - 1)
  convert (hid.const_mul ((q : ℝ) - 3)).mul hp using 1 <;> try rfl
  rw [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one, Nat.sub_sub,
    show (1 - x) ^ (q - 1) = (1 - x) ^ (q - 2) * (1 - x) by
      rw [← pow_succ, show q - 2 + 1 = q - 1 by omega]]
  ring

private lemma noise_deriv {q : ℕ} (hq : 12 ≤ q) (x : ℝ) :
    HasDerivAt (noise q)
      (3 * ((q : ℝ) - 1) * x * (1 - x) ^ (q - 2)) x := by
  have hq₀ : (q : ℝ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
  have hid := hasDerivAt_id' x
  have hp := (hid.const_sub 1).fun_pow (q - 1)
  have hd := (((hid.const_sub 1).fun_pow q).const_sub 1).sub ((hid.const_mul (q : ℝ)).mul hp)
  convert hd.const_mul (3 / (q : ℝ)) using 1 <;> try rfl
  rw [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one, Nat.sub_sub]
  field_simp
  ring

private lemma signal_upper {q : ℕ} (hq : 12 ≤ q) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) (1 / (3 * q))) : Real.sqrt (signal q x) ≤ 3 / 5 := by
  have hqr : (12 : ℝ) ≤ q := by exact_mod_cast hq
  have hx₀ := hx.1
  obtain ⟨hqx, hx₁⟩ := in_range hq hx
  have hy₀ : 0 ≤ 1 - x := by linarith
  have hy₁ : 1 - x ≤ 1 := by linarith
  apply Real.sqrt_le_iff.mpr
  refine ⟨by norm_num, ?_⟩
  unfold signal
  calc
    _ ≤ ((q : ℝ) - 3) * x * 1 :=
      mul_le_mul_of_nonneg_left (pow_le_one₀ hy₀ hy₁) (mul_nonneg (by linarith) hx₀)
    _ ≤ _ := by linarith

private lemma noise_lower {q : ℕ} (hq : 12 ≤ q) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) (1 / (3 * q))) : (33 / 10 * x) ^ 2 ≤ noise q x := by
  have hqr : (12 : ℝ) ≤ q := by exact_mod_cast hq
  have hq₀ : 0 < (q : ℝ) := by linarith
  have hq₁ : 0 ≤ (q : ℝ) - 1 := by linarith
  have hx₀ := hx.1
  obtain ⟨hqx, hx₁⟩ := in_range hq hx
  have hp : (2 / 3 : ℝ) ≤ (1 - x) ^ (q - 2) := by
    have hb := one_add_mul_le_pow (a := -x) (by linarith) (q - 2)
    rw [Nat.cast_sub (by omega : 2 ≤ q), Nat.cast_ofNat, ← sub_eq_add_neg] at hb
    linarith
  have hw := (tail_bounds q (by omega) x hx₀ hx₁.le).1
  unfold noise
  calc
    _ ≤ ((q : ℝ) - 1) * x ^ 2 := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg x)
    _ = 3 / (q : ℝ) * ((q : ℝ) * (q - 1) / 2 * x ^ 2 * (2 / 3)) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (le_trans (mul_le_mul_of_nonneg_left hp (by positivity)) hw) (by positivity)

-- After removing the common derivative factor (1-x)^(q-2), it suffices
-- to use √signal ≤ 3/5, √noise ≥ 33x/10 and 1-qx ≥ 2/3.
-- These rational bounds make the coefficient comparison sharp at q = 12.
private lemma compare_rates {q : ℕ} (hq : 12 ≤ q) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) (1 / (3 * q))) :
    3 * ((q : ℝ) - 1) * x * Real.sqrt (signal q x) ≤
      ((q : ℝ) - 3) * (1 - q * x) * Real.sqrt (noise q x) := by
  have hqr : (12 : ℝ) ≤ q := by exact_mod_cast hq
  have hq₁ : 0 ≤ (q : ℝ) - 1 := by linarith
  have hq₃ : 0 ≤ (q : ℝ) - 3 := by linarith
  have hx₀ := hx.1
  have hqx := (in_range hq hx).1
  have hnear : (2 / 3 : ℝ) ≤ 1 - q * x := by linarith
  have hcoeff : 3 * ((q : ℝ) - 1) * (3 / 5) ≤ ((q : ℝ) - 3) * (2 / 3) * (33 / 10) := by
    linarith
  calc
    _ ≤ 3 * ((q : ℝ) - 1) * x * (3 / 5) :=
      mul_le_mul_of_nonneg_left (signal_upper hq hx) (by positivity)
    _ = 3 * ((q : ℝ) - 1) * (3 / 5) * x := by ring
    _ ≤ ((q : ℝ) - 3) * (2 / 3) * (33 / 10) * x :=
      mul_le_mul_of_nonneg_right hcoeff hx₀
    _ = ((q : ℝ) - 3) * (2 / 3) * (33 / 10 * x) := by ring
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left hnear hq₃)
      (Real.le_sqrt_of_sq_le (noise_lower hq hx)) (by positivity)
      (mul_nonneg hq₃ (by linarith))

private lemma gap_deriv {q : ℕ} (hq : 12 ≤ q) {x : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) (1 / (3 * q))) :
    DifferentiableAt ℝ (gap q) x ∧ 0 ≤ deriv (gap q) x := by
  have hi := Set.Ioo_subset_Icc_self hx
  have hqr : (12 : ℝ) ≤ q := by exact_mod_cast hq
  have hq₃ : 0 < (q : ℝ) - 3 := by linarith
  have hx₀ := hx.1
  have hy := sub_pos.mpr (in_range hq hi).2
  have hS : 0 < signal q x := by unfold signal; positivity
  have hN : 0 < noise q x := lt_of_lt_of_le (by positivity) (noise_lower hq hi)
  have hS' := (signal_deriv hq x).sqrt hS.ne'
  have hN' := (noise_deriv hq x).sqrt hN.ne'
  have hd := hS'.sub hN'
  refine ⟨hd.differentiableAt, ?_⟩
  rw [show deriv (gap q) x = _ from hd.deriv, sub_nonneg]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  have hb := mul_le_mul_of_nonneg_right (compare_rates hq hi)
    (show 0 ≤ 2 * (1 - x) ^ (q - 2) by positivity)
  linarith only [hb]

private lemma mono {q : ℕ} (hq : 12 ≤ q) :
    MonotoneOn (hql q ((q : ℝ) - 3)) (Set.Icc 0 (1 / (3 * q))) := by
  have hgap : MonotoneOn (gap q) (Set.Icc 0 (1 / (3 * (q : ℝ)))) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · unfold gap signal noise wNormSq
      fun_prop
    · rw [interior_Icc]
      exact fun x hx => (gap_deriv hq hx).1.differentiableWithinAt
    · rw [interior_Icc]
      exact fun x hx => (gap_deriv hq hx).2
  intro x hx y hy hxy
  rw [hql_eq hq hx, hql_eq hq hy]
  exact pow_le_pow_left₀ (le_max_right _ _) (max_le_max (hgap hx hy hxy) le_rfl) _

private lemma signal_lower {q : ℕ} (hq : 12 ≤ q) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) (1 / (3 * q))) :
    Real.sqrt (q * x) * (1 - 2 / q - ((q : ℝ) - 1) / 2 * x) ≤ Real.sqrt (signal q x) := by
  have hqr : (12 : ℝ) ≤ q := by exact_mod_cast hq
  have hq₀ : 0 < (q : ℝ) := by linarith
  have hq₁ : 0 ≤ (q : ℝ) - 1 := by linarith
  have hq₃ : 0 ≤ (q : ℝ) - 3 := by linarith
  have hx₀ := hx.1
  obtain ⟨hqx, hx₁⟩ := in_range hq hx
  have hy : 0 ≤ 1 - x := by linarith
  have hbase : Real.sqrt (q * x) * (1 - 2 / q) ≤ Real.sqrt (((q : ℝ) - 3) * x) := by
    apply Real.le_sqrt_of_sq_le
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    have hco : (q : ℝ) * (1 - 2 / q) ^ 2 ≤ (q : ℝ) - 3 := by
      field_simp
      linarith
    linarith only [mul_le_mul_of_nonneg_right hco hx₀]
  -- Bernoulli's inequality applies even when (q-1)/2 is a half integer.
  have hpow : 1 - ((q : ℝ) - 1) / 2 * x ≤ Real.sqrt ((1 - x) ^ (q - 1)) := by
    have hb := one_add_mul_self_le_rpow_one_add (s := -x) (by linarith)
      (p := ((q : ℝ) - 1) / 2) (by linarith)
    rw [← sub_eq_add_neg] at hb
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast_mul hy, Nat.cast_sub (by omega : 1 ≤ q),
      Nat.cast_one, show ((q : ℝ) - 1) * (1 / 2) = ((q : ℝ) - 1) / 2 by ring]
    linarith
  unfold signal
  rw [Real.sqrt_mul (mul_nonneg hq₃ hx₀)]
  calc
    _ ≤ Real.sqrt (q * x) * ((1 - 2 / q) * (1 - ((q : ℝ) - 1) / 2 * x)) := by
      apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
      linarith only [show 0 ≤ 2 / (q : ℝ) * (((q : ℝ) - 1) / 2 * x) by positivity]
    _ = Real.sqrt (q * x) * (1 - 2 / q) * (1 - ((q : ℝ) - 1) / 2 * x) := by rw [mul_assoc]
    _ ≤ _ := mul_le_mul hbase hpow (by linarith) (Real.sqrt_nonneg _)

private lemma noise_upper {q : ℕ} (hq : 12 ≤ q) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) (1 / (3 * q))) :
    Real.sqrt (noise q x) ≤ Real.sqrt (q * x) *
      (Real.sqrt (3 * ((q : ℝ) - 1) / (2 * q)) * Real.sqrt x) := by
  have hqr : (12 : ℝ) ≤ q := by exact_mod_cast hq
  have hq₀ : 0 < (q : ℝ) := by linarith
  have hq₁ : 0 ≤ (q : ℝ) - 1 := by linarith
  have hx₀ := hx.1
  have hw := (tail_bounds q (by omega) x hx₀ (in_range hq hx).2.le).2
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), Real.sq_sqrt hx₀]
  unfold noise
  calc
    _ ≤ 3 / (q : ℝ) * ((q : ℝ) * (q - 1) / 2 * x ^ 2) :=
      mul_le_mul_of_nonneg_left hw (by positivity)
    _ = _ := by ring

end D11

theorem solution (q : ℕ) (hq : 12 ≤ q) :
    MonotoneOn (hql q ((q : ℝ) - 3)) (Set.Icc 0 (1 / (3 * q))) ∧
      ∀ x ∈ Set.Icc (0 : ℝ) (1 / (3 * q)),
        q * x * (max (1 - 2 / q - ((q : ℝ) - 1) / 2 * x -
          Real.sqrt (3 * ((q : ℝ) - 1) / (2 * q)) * Real.sqrt x) 0) ^ 2 ≤ hql q ((q : ℝ) - 3) x := by
  refine ⟨D11.mono hq, ?_⟩
  intro x hx
  have hx₀ := hx.1
  have hs := D11.signal_lower hq hx
  have hn := D11.noise_upper hq hx
  rw [D11.hql_eq hq hx]
  let a := 1 - 2 / (q : ℝ) - ((q : ℝ) - 1) / 2 * x -
    Real.sqrt (3 * ((q : ℝ) - 1) / (2 * q)) * Real.sqrt x
  have hgap : Real.sqrt (q * x) * a ≤ D11.gap q x := by
    unfold a D11.gap
    rw [mul_sub]
    exact sub_le_sub hs hn
  calc
    _ = (Real.sqrt (q * x) * max a 0) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
    _ ≤ _ := by
      rw [mul_max_of_nonneg _ _ (Real.sqrt_nonneg _), mul_zero]
      exact pow_le_pow_left₀ (le_max_right _ _) (max_le_max hgap le_rfl) _

