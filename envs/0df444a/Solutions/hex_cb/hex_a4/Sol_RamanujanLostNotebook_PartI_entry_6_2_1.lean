-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_6_2_1
-- status  : ACCEPTED   (prove)
-- author  : @ichxorya
-- created : 2026-12-11T10:05:24.581492+00:00
-- url     : https://prove2.me/submissions/8d8cb6d2-779b-48bf-95d5-4e836f4ae3f9

import Definitions.hex_fa.hex_45.Def_RamanujanLostNotebook_PartI_ch06_ch6Continuants
import Definitions.hex_e1.hex_24.Def_RamanujanLostNotebook_PartI_ch06_ch6G
import Definitions.hex_fc.hex_55.Def_RamanujanLostNotebook_PartI_ch06_ch6HasCF
import Definitions.hex_40.hex_f5.Def_RamanujanLostNotebook_PartI_ch06_ch6MainNum
import Definitions.hex_67.hex_7c.Def_RamanujanLostNotebook_PartI_ch06_ch6P
import Definitions.hex_60.hex_db.Def_RamanujanLostNotebook_PartI_ch06_ch6RegularCF
import Definitions.hex_3a.hex_9b.Def_RamanujanLostNotebook_PartI_ch06_ch6Term
import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Theorems.hex_0a.hex_9c.Thm_RamanujanLostNotebook_PartI_lemma_6_2_2_i
import Theorems.hex_02.hex_e1.Thm_RamanujanLostNotebook_PartI_lemma_6_2_2_ii

set_option autoImplicit false

open RamanujanLostNotebook.PartI

section Entry621Helpers

/-! ### Step 1: Parity and half-exponent helpers -/

private lemma summable_pow_half {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    Summable (fun m : ℕ => ρ ^ (m / 2)) := by
  set r : ℝ := Real.sqrt ρ
  have hr0 : 0 ≤ r := Real.sqrt_nonneg ρ
  have hr1 : r < 1 := by
    calc r = Real.sqrt ρ := rfl
      _ < Real.sqrt 1 := Real.sqrt_lt_sqrt hρ0 hρ1
      _ = 1 := Real.sqrt_one
  have hr_sq : r ^ 2 = ρ := Real.sq_sqrt hρ0
  rw [← summable_nat_add_iff 1]
  refine Summable.of_nonneg_of_le (fun m => pow_nonneg hρ0 _) (fun m => ?_)
    (summable_geometric_of_lt_one hr0 hr1)
  rw [← hr_sq, ← pow_mul]
  exact pow_le_pow_of_le_one hr0 hr1.le (by omega)

private lemma tendsto_pow_half_zero {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    Filter.Tendsto (fun m : ℕ => ρ ^ (m / 2)) Filter.atTop (nhds 0) :=
  (summable_pow_half hρ0 hρ1).tendsto_atTop_zero

/-! ### Step 2: Infinite q-Pochhammer nonvanishing and tail limit `→ 1` -/

private lemma finite_prod_sub_one_norm_le {z : ℕ → ℂ} (n : ℕ)
    (hsum : (∑ k ∈ Finset.range n, ‖z k‖) ≤ 1 / 3) :
    ‖(∏ k ∈ Finset.range n, (1 + z k)) - 1‖ ≤ 2 * ∑ k ∈ Finset.range n, ‖z k‖ := by
  induction n with
  | zero => simp
  | succ m ih =>
    have hsum_m : (∑ k ∈ Finset.range m, ‖z k‖) ≤ 1 / 3 := by
      rw [Finset.sum_range_succ] at hsum
      linarith [norm_nonneg (z m)]
    have ihm := ih hsum_m
    set P : ℂ := ∏ k ∈ Finset.range m, (1 + z k)
    have hP_norm : ‖P‖ ≤ 2 := by
      calc ‖P‖ = ‖(P - 1) + 1‖ := by ring_nf
        _ ≤ ‖P - 1‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
        _ ≤ 2 * (1 / 3) + 1 := by rw [norm_one]; linarith
        _ ≤ 2 := by norm_num
    rw [Finset.prod_range_succ, Finset.sum_range_succ]
    change ‖P * (1 + z m) - 1‖ ≤ 2 * ((∑ k ∈ Finset.range m, ‖z k‖) + ‖z m‖)
    calc ‖P * (1 + z m) - 1‖
        = ‖(P - 1) + P * z m‖ := by ring_nf
      _ ≤ ‖P - 1‖ + ‖P * z m‖ := norm_add_le _ _
      _ = ‖P - 1‖ + ‖P‖ * ‖z m‖ := by rw [norm_mul]
      _ ≤ 2 * (∑ k ∈ Finset.range m, ‖z k‖) + 2 * ‖z m‖ := by
            nlinarith [norm_nonneg (z m)]
      _ = 2 * ((∑ k ∈ Finset.range m, ‖z k‖) + ‖z m‖) := by ring

private lemma qPochInf_tail_norm_sub_one_le (c q : ℂ) (hq : ‖q‖ < 1)
    (hc : ‖c‖ / (1 - ‖q‖) ≤ 1 / 3) :
    ‖qPochInf (-c) q - 1‖ ≤ 2 * (‖c‖ / (1 - ‖q‖)) := by
  have h1q_pos : 0 < 1 - ‖q‖ := sub_pos.mpr hq
  have hsum_norm : Summable (fun k : ℕ => ‖c * q ^ k‖) := by
    have hg : Summable (fun k : ℕ => ‖c‖ * ‖q‖ ^ k) :=
      (summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left ‖c‖
    refine hg.congr (fun k => ?_)
    rw [norm_mul, norm_pow]
  have htsum_eq : (∑' k : ℕ, ‖c * q ^ k‖) = ‖c‖ / (1 - ‖q‖) := by
    have h1 : (fun k : ℕ => ‖c * q ^ k‖) = (fun k : ℕ => ‖c‖ * ‖q‖ ^ k) := by
      ext k; rw [norm_mul, norm_pow]
    rw [h1, tsum_mul_left, tsum_geometric_of_lt_one (norm_nonneg q) hq, div_eq_mul_inv]
  have hsum_c : Summable (fun k : ℕ => c * q ^ k) := summable_norm_iff.mp hsum_norm
  have hmult : Multipliable (fun k : ℕ => 1 + c * q ^ k) :=
    Complex.multipliable_one_add_of_summable hsum_c
  have hrew_prod : qPochInf (-c) q = ∏' k : ℕ, (1 + c * q ^ k) := by
    dsimp [qPochInf]
    congr 1; ext k; ring
  rw [hrew_prod]
  have htend : Filter.Tendsto
      (fun n : ℕ => ‖(∏ k ∈ Finset.range n, (1 + c * q ^ k)) - 1‖)
      Filter.atTop (nhds ‖(∏' k : ℕ, (1 + c * q ^ k)) - 1‖) :=
    (((hmult.hasProd_iff_tendsto_nat.mp hmult.hasProd).sub tendsto_const_nhds).norm)
  refine le_of_tendsto htend (Filter.Eventually.of_forall (fun n => ?_))
  have hpart_le : (∑ k ∈ Finset.range n, ‖c * q ^ k‖) ≤ ‖c‖ / (1 - ‖q‖) := by
    rw [← htsum_eq]
    exact hsum_norm.sum_le_tsum (Finset.range n) (fun _ _ => norm_nonneg _)
  exact le_trans (finite_prod_sub_one_norm_le n (le_trans hpart_le hc))
    (by linarith)

private lemma qPochInf_neg_ne_zero {b q : ℂ} (hq : ‖q‖ < 1)
    (hb : ∀ k : ℕ, 1 + b * q ^ (k + 1) ≠ 0) :
    qPochInf (-b * q) q ≠ 0 := by
  have h1q_pos : 0 < 1 - ‖q‖ := sub_pos.mpr hq
  have htend0 : Filter.Tendsto
      (fun N : ℕ => ‖b * q ^ (N + 1)‖ / (1 - ‖q‖)) Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun N : ℕ => (‖b‖ * ‖q‖ / (1 - ‖q‖)) * ‖q‖ ^ N)
        Filter.atTop (nhds ((‖b‖ * ‖q‖ / (1 - ‖q‖)) * 0)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg q) hq).const_mul _
    rw [mul_zero] at h1
    refine h1.congr (fun N => ?_)
    rw [pow_succ', norm_mul, norm_mul, norm_pow]
    ring
  have hev : ∀ᶠ N : ℕ in Filter.atTop, ‖b * q ^ (N + 1)‖ / (1 - ‖q‖) ≤ 1 / 3 :=
    htend0.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 3))
  obtain ⟨N0, hN0⟩ := hev.exists
  have htail_le := qPochInf_tail_norm_sub_one_le (b * q ^ (N0 + 1)) q hq hN0
  have htail_ne : qPochInf (-(b * q ^ (N0 + 1))) q ≠ 0 := by
    intro h0
    rw [h0, zero_sub, norm_neg, norm_one] at htail_le
    linarith
  -- Factor qPochInf (-b * q) q into the first N0 factors times the tail
  let f : ℕ → ℂ := fun k => 1 - (-b * q) * q ^ k
  have hf_mult : Multipliable f := by
    have hsum : Summable (fun k : ℕ => b * q * q ^ k) := by
      refine summable_norm_iff.mp ?_
      have hg : Summable (fun k : ℕ => ‖b * q‖ * ‖q‖ ^ k) :=
        (summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left ‖b * q‖
      exact hg.congr (fun k => by simp only [norm_mul, norm_pow])
    have hm := Complex.multipliable_one_add_of_summable hsum
    refine hm.congr (fun k => ?_)
    dsimp [f]; ring
  have hf_shift_mult : Multipliable (fun k : ℕ => f (N0 + k)) := by
    have hsum : Summable (fun k : ℕ => (b * q ^ (N0 + 1)) * q ^ k) := by
      refine summable_norm_iff.mp ?_
      have hg : Summable (fun k : ℕ => ‖b * q ^ (N0 + 1)‖ * ‖q‖ ^ k) :=
        (summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left _
      exact hg.congr (fun k => by simp only [norm_mul, norm_pow])
    have hm := Complex.multipliable_one_add_of_summable hsum
    refine hm.congr (fun k => ?_)
    dsimp [f]
    rw [pow_add, pow_succ]
    ring
  have hsplit : qPochInf (-b * q) q =
      (∏ k ∈ Finset.range N0, f k) * qPochInf (-(b * q ^ (N0 + 1))) q := by
    have ht1 : Filter.Tendsto (fun n : ℕ => ∏ k ∈ Finset.range (N0 + n), f k)
        Filter.atTop (nhds (qPochInf (-b * q) q)) := by
      have h0 : Filter.Tendsto (fun n : ℕ => ∏ k ∈ Finset.range n, f k)
          Filter.atTop (nhds (∏' k : ℕ, f k)) :=
        hf_mult.hasProd_iff_tendsto_nat.mp hf_mult.hasProd
      have hcomp : Filter.Tendsto (fun n : ℕ => ∏ k ∈ Finset.range (n + N0), f k)
          Filter.atTop (nhds (qPochInf (-b * q) q)) := h0.comp (Filter.tendsto_add_atTop_nat N0)
      exact hcomp.congr (fun n => by rw [add_comm])
    have htail_eq : (∏' k : ℕ, f (N0 + k)) = qPochInf (-(b * q ^ (N0 + 1))) q := by
      dsimp [qPochInf, f]
      congr 1; ext k
      rw [pow_add, pow_succ]
      ring
    have ht2 : Filter.Tendsto
        (fun n : ℕ => (∏ k ∈ Finset.range N0, f k) * (∏ k ∈ Finset.range n, f (N0 + k)))
        Filter.atTop (nhds ((∏ k ∈ Finset.range N0, f k) * qPochInf (-(b * q ^ (N0 + 1))) q)) := by
      rw [← htail_eq]
      exact (hf_shift_mult.hasProd_iff_tendsto_nat.mp hf_shift_mult.hasProd).const_mul _
    have hcongr : ∀ n : ℕ,
        (∏ k ∈ Finset.range (N0 + n), f k) =
          (∏ k ∈ Finset.range N0, f k) * (∏ k ∈ Finset.range n, f (N0 + k)) :=
      fun n => Finset.prod_range_add f N0 n
    simp_rw [hcongr] at ht1
    exact tendsto_nhds_unique ht1 ht2
  rw [hsplit]
  refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr (fun k _ => ?_)) htail_ne
  have hfk : f k = 1 + b * q ^ (k + 1) := by
    dsimp [f]; rw [pow_succ]; ring
  rw [hfk]
  exact hb k

private lemma tendsto_qPochInf_shifted (b q : ℂ) (hq : ‖q‖ < 1) :
    Filter.Tendsto (fun m : ℕ => qPochInf (-(b * q ^ (m / 2)) * q) q)
      Filter.atTop (nhds 1) := by
  have h1q_pos : 0 < 1 - ‖q‖ := sub_pos.mpr hq
  have hbound_0 : Filter.Tendsto
      (fun m : ℕ => 2 * (‖b * q ^ (m / 2) * q‖ / (1 - ‖q‖))) Filter.atTop (nhds 0) := by
    have h1 := (tendsto_pow_half_zero (norm_nonneg q) hq).const_mul
      (2 * (‖b‖ * ‖q‖ / (1 - ‖q‖)))
    rw [mul_zero] at h1
    refine h1.congr (fun m => ?_)
    rw [norm_mul, norm_mul, norm_pow]
    ring
  have hev_small : ∀ᶠ m : ℕ in Filter.atTop,
      ‖b * q ^ (m / 2) * q‖ / (1 - ‖q‖) ≤ 1 / 3 := by
    have h0 : Filter.Tendsto (fun m : ℕ => ‖b * q ^ (m / 2) * q‖ / (1 - ‖q‖))
        Filter.atTop (nhds 0) := by
      have h := hbound_0.const_mul (1 / 2 : ℝ)
      rw [mul_zero] at h
      refine h.congr (fun m => by ring)
    exact h0.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 3))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Filter.Eventually.of_forall (fun _ => norm_nonneg _)) ?_ hbound_0
  filter_upwards [hev_small] with m hm
  have hrew : -(b * q ^ (m / 2)) * q = -(b * q ^ (m / 2) * q) := by ring
  rw [hrew]
  exact qPochInf_tail_norm_sub_one_le (b * q ^ (m / 2) * q) q hq hm

/-! ### Step 3: Limit `ch6G (a * q^((m+1)/2)) (b * q^(m/2)) (l * q^m) q → 1` -/

private lemma two_mul_tri_nat (k : ℕ) : 2 * (k * (k + 1) / 2) = k * (k + 1) := by
  rcases Nat.even_or_odd' k with ⟨c, rfl | rfl⟩
  · have h : 2 * c * (2 * c + 1) = (c * (2 * c + 1)) * 2 := by ring
    rw [h, Nat.mul_div_cancel _ (by norm_num)]; ring
  · have h : (2 * c + 1) * (2 * c + 1 + 1) = ((2 * c + 1) * (c + 1)) * 2 := by ring
    rw [h, Nat.mul_div_cancel _ (by norm_num)]; ring

private lemma summable_tri_majorant {ρ D : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hD : 0 < D) :
    Summable (fun n : ℕ => ρ ^ ((n + 1) * (n + 2) / 2) * D ^ (n + 1)) := by
  by_cases hρz : ρ = 0
  · subst hρz
    refine summable_of_ne_finset_zero (s := ∅) (fun n _ => ?_)
    have hpos : (n + 1) * (n + 2) / 2 ≠ 0 := by
      have h2 := two_mul_tri_nat (n + 1)
      have : 2 * 1 ≤ (n + 1) * (n + 2) := by nlinarith
      omega
    rw [zero_pow hpos, zero_mul]
  · have hρ_pos : 0 < ρ := lt_of_le_of_ne hρ0 (Ne.symm hρz)
    have hlog_neg : Real.log ρ < 0 := Real.log_neg hρ_pos hρ1
    have hneg_pos : 0 < -Real.log ρ := by linarith
    obtain ⟨N0, hN0⟩ := exists_nat_gt (2 * Real.log (2 * D) / (-Real.log ρ))
    rw [← summable_nat_add_iff N0]
    have hgeom : Summable (fun m : ℕ => ((1 / 2 : ℝ) ^ (N0 + 1)) * (1 / 2 : ℝ) ^ m) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).mul_left _
    refine Summable.of_nonneg_of_le (fun m => by positivity) (fun m => ?_) hgeom
    set j : ℕ := m + N0 + 1
    have hj_ge : (N0 : ℝ) < (j : ℝ) := by
      dsimp [j]; exact_mod_cast (by omega : N0 < m + N0 + 1)
    have hj_gt : 2 * Real.log (2 * D) / (-Real.log ρ) < (j : ℝ) := lt_trans hN0 hj_ge
    have hmul_lt : 2 * Real.log (2 * D) < (j : ℝ) * (-Real.log ρ) :=
      (div_lt_iff₀ hneg_pos).mp hj_gt
    have h_rpow_lt : ρ ^ (((j : ℝ) + 1) / 2) < (2 * D)⁻¹ := by
      rw [Real.rpow_def_of_pos hρ_pos]
      have hlin : Real.log ρ * (((j : ℝ) + 1) / 2) < -Real.log (2 * D) := by
        nlinarith [hlog_neg]
      calc Real.exp (Real.log ρ * (((j : ℝ) + 1) / 2))
          < Real.exp (-Real.log (2 * D)) := Real.exp_lt_exp.mpr hlin
        _ = (Real.exp (Real.log (2 * D)))⁻¹ := Real.exp_neg _
        _ = (2 * D)⁻¹ := by rw [Real.exp_log (by positivity)]
    have hbase_le : ρ ^ (((j : ℝ) + 1) / 2) * D ≤ 1 / 2 := by
      calc ρ ^ (((j : ℝ) + 1) / 2) * D
          ≤ (2 * D)⁻¹ * D := mul_le_mul_of_nonneg_right h_rpow_lt.le hD.le
        _ = 1 / 2 := by field_simp [hD.ne']
    have htri_eq : ((j * (j + 1) / 2 : ℕ) : ℝ) = (((j : ℝ) + 1) / 2) * (j : ℝ) := by
      have h2 := congrArg (Nat.cast (R := ℝ)) (two_mul_tri_nat j)
      push_cast at h2
      linarith
    have hrew : ρ ^ ((m + N0 + 1) * (m + N0 + 2) / 2) * D ^ (m + N0 + 1) =
        (ρ ^ (((j : ℝ) + 1) / 2) * D) ^ j := by
      have hj1 : m + N0 + 2 = j + 1 := rfl
      change ρ ^ (j * (m + N0 + 2) / 2) * D ^ j = _
      rw [hj1, mul_pow, ← Real.rpow_natCast ρ (j * (j + 1) / 2), htri_eq,
        Real.rpow_mul hρ0, Real.rpow_natCast]
    rw [hrew]
    calc (ρ ^ (((j : ℝ) + 1) / 2) * D) ^ j
        ≤ (1 / 2 : ℝ) ^ j := pow_le_pow_left₀ (by positivity) hbase_le j
      _ = ((1 / 2 : ℝ) ^ (N0 + 1)) * (1 / 2 : ℝ) ^ m := by
          have : j = (N0 + 1) + m := by dsimp [j]; omega
          rw [this, pow_add]

private lemma norm_qPoch_ge (z q : ℂ) {δ : ℝ} (hδ : 0 < δ)
    (hfac : ∀ k : ℕ, δ ≤ ‖1 - z * q ^ k‖) (n : ℕ) :
    δ ^ n ≤ ‖qPoch z q n‖ := by
  induction n with
  | zero => simp [qPoch]
  | succ m ih =>
    dsimp [qPoch] at ih ⊢
    rw [Finset.prod_range_succ, norm_mul, pow_succ]
    exact mul_le_mul ih (hfac m) hδ.le (norm_nonneg _)

private lemma tendsto_ch6G_shifted (a b l q : ℂ) (hq : ‖q‖ < 1)
    (hb : ∀ k : ℕ, 1 + b * q ^ (k + 1) ≠ 0) :
    Filter.Tendsto
      (fun m : ℕ => ch6G (a * q ^ ((m + 1) / 2)) (b * q ^ (m / 2)) (l * q ^ m) q)
      Filter.atTop (nhds 1) := by
  have h1q_pos : 0 < 1 - ‖q‖ := sub_pos.mpr hq
  set R : ℝ := ‖a‖ + ‖l‖ + 1
  have hR_pos : 1 ≤ R := by dsimp [R]; linarith [norm_nonneg a, norm_nonneg l]
  have hR0 : 0 < R := by linarith
  set D : ℝ := 2 * R / (1 - ‖q‖)
  have hD_pos : 0 < D := by dsimp [D]; positivity
  have hmaj := summable_tri_majorant (norm_nonneg q) hq hD_pos
  set S : ℝ := ∑' n : ℕ, ‖q‖ ^ ((n + 1) * (n + 2) / 2) * D ^ (n + 1)
  have hev_b : ∀ᶠ m : ℕ in Filter.atTop, ‖b‖ * ‖q‖ ^ (m / 2) ≤ 1 / 2 := by
    have h0 := (tendsto_pow_half_zero (norm_nonneg q) hq).const_mul ‖b‖
    rw [mul_zero] at h0
    exact h0.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  have hbound_0 : Filter.Tendsto (fun m : ℕ => S * ‖q‖ ^ (m / 2)) Filter.atTop (nhds 0) := by
    have h := (tendsto_pow_half_zero (norm_nonneg q) hq).const_mul S
    simpa using h
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Filter.Eventually.of_forall (fun _ => norm_nonneg _)) ?_ hbound_0
  filter_upwards [hev_b] with m hm_b
  set am : ℂ := a * q ^ ((m + 1) / 2)
  set bm : ℂ := b * q ^ (m / 2)
  set lm : ℂ := l * q ^ m
  have hbm_nz : ∀ k : ℕ, 1 + bm * q ^ (k + 1) ≠ 0 := by
    intro k
    dsimp [bm]
    rw [show b * q ^ (m / 2) * q ^ (k + 1) = b * q ^ ((m / 2 + k) + 1) by
      rw [mul_assoc, ← pow_add]; ring_nf]
    exact hb (m / 2 + k)
  have hsum_m : Summable (ch6Term am bm lm q) :=
    (lemma_6_2_2_i am bm lm q hq hbm_nz).1
  have hterm0 : ch6Term am bm lm q 0 = 1 := by
    dsimp [ch6Term, qPoch]
    simp
  have hG_sub : ch6G am bm lm q - 1 = ∑' n : ℕ, ch6Term am bm lm q (n + 1) := by
    dsimp [ch6G]
    rw [hsum_m.tsum_eq_zero_add, hterm0]
    ring
  rw [hG_sub]
  have hterm_le : ∀ n : ℕ,
      ‖ch6Term am bm lm q (n + 1)‖ ≤
        ‖q‖ ^ (m / 2) * (‖q‖ ^ ((n + 1) * (n + 2) / 2) * D ^ (n + 1)) := by
    intro n
    dsimp [ch6Term]
    rw [norm_div, norm_mul, norm_mul, norm_pow]
    -- Numerator bound
    have hnum_0 : ‖am + lm * q ^ 0‖ ≤ R * ‖q‖ ^ (m / 2) := by
      dsimp [am, lm]
      rw [pow_zero, mul_one]
      have h1 : ‖q‖ ^ ((m + 1) / 2) ≤ ‖q‖ ^ (m / 2) :=
        pow_le_pow_of_le_one (norm_nonneg q) hq.le (by omega)
      have h2 : ‖q‖ ^ m ≤ ‖q‖ ^ (m / 2) :=
        pow_le_pow_of_le_one (norm_nonneg q) hq.le (by omega)
      calc ‖a * q ^ ((m + 1) / 2) + l * q ^ m‖
          ≤ ‖a * q ^ ((m + 1) / 2)‖ + ‖l * q ^ m‖ := norm_add_le _ _
        _ = ‖a‖ * ‖q‖ ^ ((m + 1) / 2) + ‖l‖ * ‖q‖ ^ m := by
              rw [norm_mul, norm_mul, norm_pow, norm_pow]
        _ ≤ ‖a‖ * ‖q‖ ^ (m / 2) + ‖l‖ * ‖q‖ ^ (m / 2) := by
              nlinarith [norm_nonneg a, norm_nonneg l]
        _ ≤ R * ‖q‖ ^ (m / 2) := by
              dsimp [R]; nlinarith [pow_nonneg (norm_nonneg q) (m / 2)]
    have hnum_k : ∀ k : ℕ, ‖am + lm * q ^ k‖ ≤ R := by
      intro k
      dsimp [am, lm]
      have h1 : ‖q‖ ^ ((m + 1) / 2) ≤ 1 := pow_le_one₀ (norm_nonneg q) hq.le
      have h2 : ‖q‖ ^ (m + k) ≤ 1 := pow_le_one₀ (norm_nonneg q) hq.le
      calc ‖a * q ^ ((m + 1) / 2) + l * q ^ m * q ^ k‖
          ≤ ‖a * q ^ ((m + 1) / 2)‖ + ‖l * (q ^ m * q ^ k)‖ := by
              rw [mul_assoc]; exact norm_add_le _ _
        _ = ‖a‖ * ‖q‖ ^ ((m + 1) / 2) + ‖l‖ * ‖q‖ ^ (m + k) := by
              rw [norm_mul, norm_mul, ← pow_add, norm_pow, norm_pow]
        _ ≤ ‖a‖ * 1 + ‖l‖ * 1 := by nlinarith [norm_nonneg a, norm_nonneg l]
        _ ≤ R := by dsimp [R]; linarith
    have hprod_num : ‖∏ k ∈ Finset.range (n + 1), (am + lm * q ^ k)‖ ≤
        ‖q‖ ^ (m / 2) * R ^ (n + 1) := by
      rw [Finset.prod_range_succ', norm_mul]
      have htail_prod : ‖∏ k ∈ Finset.range n, (am + lm * q ^ (k + 1))‖ ≤ R ^ n := by
        clear hnum_0
        induction n with
        | zero => simp
        | succ j ih =>
          rw [Finset.prod_range_succ, norm_mul, pow_succ]
          exact mul_le_mul ih (hnum_k (j + 1)) (norm_nonneg _) (pow_nonneg hR0.le j)
      calc ‖∏ k ∈ Finset.range n, (am + lm * q ^ (k + 1))‖ * ‖am + lm * q ^ 0‖
          ≤ R ^ n * (R * ‖q‖ ^ (m / 2)) :=
            mul_le_mul htail_prod hnum_0 (norm_nonneg _) (by positivity)
        _ = ‖q‖ ^ (m / 2) * R ^ (n + 1) := by rw [pow_succ]; ring
    -- Denominator lower bounds
    have hden_q : (1 - ‖q‖) ^ (n + 1) ≤ ‖qPoch q q (n + 1)‖ := by
      refine norm_qPoch_ge q q h1q_pos (fun k => ?_) (n + 1)
      have hqk : ‖q * q ^ k‖ ≤ ‖q‖ := by
        rw [norm_mul, norm_pow]
        have : ‖q‖ ^ k ≤ 1 := pow_le_one₀ (norm_nonneg q) hq.le
        nlinarith [norm_nonneg q]
      have htri := norm_sub_norm_le (1 : ℂ) (q * q ^ k)
      rw [norm_one] at htri
      linarith
    have hden_b : (1 / 2 : ℝ) ^ (n + 1) ≤ ‖qPoch (-bm * q) q (n + 1)‖ := by
      refine norm_qPoch_ge (-bm * q) q (by norm_num) (fun k => ?_) (n + 1)
      have hbk : ‖(-bm * q) * q ^ k‖ ≤ 1 / 2 := by
        dsimp [bm]
        simp only [norm_mul, norm_neg, norm_pow]
        have hq1 : ‖q‖ * ‖q‖ ^ k ≤ 1 := by
          rw [← pow_succ']
          exact pow_le_one₀ (norm_nonneg q) hq.le
        calc ‖b‖ * ‖q‖ ^ (m / 2) * ‖q‖ * ‖q‖ ^ k
            = (‖b‖ * ‖q‖ ^ (m / 2)) * (‖q‖ * ‖q‖ ^ k) := by ring
          _ ≤ (1 / 2) * 1 := mul_le_mul hm_b hq1 (by positivity) (by norm_num)
          _ = 1 / 2 := mul_one _
      have htri := norm_sub_norm_le (1 : ℂ) ((-bm * q) * q ^ k)
      rw [norm_one] at htri
      linarith
    have hden_prod : ((1 - ‖q‖) * (1 / 2)) ^ (n + 1) ≤
        ‖qPoch q q (n + 1)‖ * ‖qPoch (-bm * q) q (n + 1)‖ := by
      rw [mul_pow]
      exact mul_le_mul hden_q hden_b (by positivity) (by positivity)
    have hden_pos : 0 < ((1 - ‖q‖) * (1 / 2)) ^ (n + 1) := by positivity
    calc ‖∏ k ∈ Finset.range (n + 1), (am + lm * q ^ k)‖ * ‖q‖ ^ ((n + 1) * (n + 1 + 1) / 2) /
          (‖qPoch q q (n + 1)‖ * ‖qPoch (-bm * q) q (n + 1)‖)
        ≤ (‖q‖ ^ (m / 2) * R ^ (n + 1) * ‖q‖ ^ ((n + 1) * (n + 2) / 2)) /
            (((1 - ‖q‖) * (1 / 2)) ^ (n + 1)) := by
          have hnum_le :
              ‖∏ k ∈ Finset.range (n + 1), (am + lm * q ^ k)‖ *
                  ‖q‖ ^ ((n + 1) * (n + 2) / 2) ≤
                ‖q‖ ^ (m / 2) * R ^ (n + 1) * ‖q‖ ^ ((n + 1) * (n + 2) / 2) :=
            mul_le_mul_of_nonneg_right hprod_num (by positivity)
          exact div_le_div₀ (by positivity) hnum_le hden_pos hden_prod
      _ = ‖q‖ ^ (m / 2) * (‖q‖ ^ ((n + 1) * (n + 2) / 2) * D ^ (n + 1)) := by
          have hD_eq : R / ((1 - ‖q‖) * (1 / 2)) = D := by
            dsimp [D]; field_simp [h1q_pos.ne']
          rw [← hD_eq, div_pow]
          field_simp [hden_pos.ne']
  have hsum_shift_norm : Summable (fun n : ℕ => ‖ch6Term am bm lm q (n + 1)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_le (hmaj.mul_left _)
  calc ‖∑' n : ℕ, ch6Term am bm lm q (n + 1)‖
      ≤ ∑' n : ℕ, ‖ch6Term am bm lm q (n + 1)‖ :=
        norm_tsum_le_tsum_norm hsum_shift_norm
    _ ≤ ∑' n : ℕ, ‖q‖ ^ (m / 2) * (‖q‖ ^ ((n + 1) * (n + 2) / 2) * D ^ (n + 1)) :=
        Summable.tsum_le_tsum hterm_le hsum_shift_norm (hmaj.mul_left _)
    _ = S * ‖q‖ ^ (m / 2) := by
        rw [tsum_mul_left]; dsimp [S]; ring

/-! ### Step 4: Convergence of continuants and backward-recurrence evaluation -/

private lemma continuant_pair_converges {u : ℕ → ℂ}
    (hu : Summable (fun n : ℕ => ‖u (n + 1)‖))
    (s : ℕ → ℂ × ℂ)
    (hstep : ∀ n : ℕ, s (n + 1) = ((s n).2, (1 : ℂ) * (s n).2 + u (n + 1) * (s n).1)) :
    ∃ L : ℂ,
      Filter.Tendsto (fun n : ℕ => (s n).2) Filter.atTop (nhds L) ∧
      Filter.Tendsto (fun n : ℕ => (s n).1) Filter.atTop (nhds L) := by
  let M : ℕ → ℝ := fun n => max ‖(s n).1‖ ‖(s n).2‖
  have hM_ind : ∀ n : ℕ,
      M n ≤ M 0 * Real.exp (∑ k ∈ Finset.range n, ‖u (k + 1)‖) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hM0_nn : 0 ≤ M 0 := le_max_of_le_left (norm_nonneg _)
      have hMn_nn : 0 ≤ M n := le_max_of_le_left (norm_nonneg _)
      have h1 : ‖(s (n + 1)).1‖ ≤ (1 + ‖u (n + 1)‖) * M n := by
        rw [hstep n]
        dsimp
        calc ‖(s n).2‖ ≤ M n := le_max_right _ _
          _ ≤ (1 + ‖u (n + 1)‖) * M n := by nlinarith [norm_nonneg (u (n + 1))]
      have h2 : ‖(s (n + 1)).2‖ ≤ (1 + ‖u (n + 1)‖) * M n := by
        rw [hstep n]
        dsimp
        rw [one_mul]
        calc ‖(s n).2 + u (n + 1) * (s n).1‖
            ≤ ‖(s n).2‖ + ‖u (n + 1) * (s n).1‖ := norm_add_le _ _
          _ = ‖(s n).2‖ + ‖u (n + 1)‖ * ‖(s n).1‖ := by rw [norm_mul]
          _ ≤ M n + ‖u (n + 1)‖ * M n := by
                have ha : ‖(s n).2‖ ≤ M n := le_max_right _ _
                have hb : ‖(s n).1‖ ≤ M n := le_max_left _ _
                nlinarith [norm_nonneg (u (n + 1))]
          _ = (1 + ‖u (n + 1)‖) * M n := by ring
      have hmax : M (n + 1) ≤ (1 + ‖u (n + 1)‖) * M n := max_le h1 h2
      have hexp : 1 + ‖u (n + 1)‖ ≤ Real.exp ‖u (n + 1)‖ := by
        have h := Real.add_one_le_exp ‖u (n + 1)‖
        linarith
      rw [Finset.sum_range_succ, Real.exp_add]
      calc M (n + 1)
          ≤ (1 + ‖u (n + 1)‖) * M n := hmax
        _ ≤ Real.exp ‖u (n + 1)‖ * (M 0 * Real.exp (∑ k ∈ Finset.range n, ‖u (k + 1)‖)) :=
              mul_le_mul hexp ih hMn_nn (Real.exp_pos _).le
        _ = M 0 * (Real.exp (∑ k ∈ Finset.range n, ‖u (k + 1)‖) * Real.exp ‖u (n + 1)‖) := by
              ring
  set K : ℝ := M 0 * Real.exp (∑' k : ℕ, ‖u (k + 1)‖)
  have hM_bound : ∀ n : ℕ, M n ≤ K := by
    intro n
    have hM0_nn : 0 ≤ M 0 := le_max_of_le_left (norm_nonneg _)
    have hle : (∑ k ∈ Finset.range n, ‖u (k + 1)‖) ≤ ∑' k : ℕ, ‖u (k + 1)‖ :=
      hu.sum_le_tsum (Finset.range n) (fun _ _ => norm_nonneg _)
    exact le_trans (hM_ind n) (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hle) hM0_nn)
  have hdiff_sum : Summable (fun n : ℕ => (s (n + 1)).2 - (s n).2) := by
    refine Summable.of_norm_bounded (hu.mul_left K) (fun n => ?_)
    have hdiff_eq : (s (n + 1)).2 - (s n).2 = u (n + 1) * (s n).1 := by
      rw [hstep n]; dsimp; ring
    rw [hdiff_eq, norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (le_trans (le_max_left _ _) (hM_bound n)) (norm_nonneg _)
  let L : ℂ := (s 0).2 + ∑' n : ℕ, ((s (n + 1)).2 - (s n).2)
  have htend_2 : Filter.Tendsto (fun n : ℕ => (s n).2) Filter.atTop (nhds L) := by
    have hpart := ((hdiff_sum.hasSum_iff_tendsto_nat).mp hdiff_sum.hasSum).const_add (s 0).2
    refine hpart.congr (fun n => ?_)
    induction n with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ← add_assoc, ih]
      ring
  have htend_1 : Filter.Tendsto (fun n : ℕ => (s n).1) Filter.atTop (nhds L) := by
    have hshift : Filter.Tendsto (fun n : ℕ => (s (n + 1)).1) Filter.atTop (nhds L) := by
      refine htend_2.congr (fun n => ?_)
      rw [hstep n]
    exact (Filter.tendsto_add_atTop_iff_nat (f := fun n => (s n).1) 1).mp hshift
  exact ⟨L, htend_2, htend_1⟩

end Entry621Helpers

theorem solution (a b l q : ℂ) (hq : ‖q‖ < 1) (hb : ∀ k : ℕ, 1 + b * q ^ (k + 1) ≠ 0)
    (hG : ch6G a b l q ≠ 0)
    (hreg : ch6RegularCF (ch6MainNum a b l q) (fun _ => 1)) :
    Summable (ch6Term a b l q) ∧
    Summable (ch6Term (a * q) b (l * q) q) ∧
    ch6HasCF true 1 (ch6MainNum a b l q) (fun _ => 1)
      (ch6G (a * q) b (l * q) q / ch6G a b l q) := by
  have _ := hreg
  have hsum0 : Summable (ch6Term a b l q) := (lemma_6_2_2_i a b l q hq hb).1
  have hsum1 : Summable (ch6Term (a * q) b (l * q) q) :=
    (lemma_6_2_2_i (a * q) b (l * q) q hq hb).1
  refine ⟨hsum0, hsum1, ?_⟩
  let u : ℕ → ℂ := ch6MainNum a b l q
  let d : ℕ → ℂ := fun _ => 1
  -- Summability of ‖u (n + 1)‖
  have hu_bound : ∀ m : ℕ, ‖u m‖ ≤ (‖a‖ + ‖b‖ + ‖l‖) * ‖q‖ ^ (m / 2) := by
    intro m
    dsimp [u, ch6MainNum]
    have hqm : ‖q‖ ^ m ≤ ‖q‖ ^ (m / 2) :=
      pow_le_pow_of_le_one (norm_nonneg q) hq.le (by omega)
    have hqm1 : ‖q‖ ^ ((m + 1) / 2) ≤ ‖q‖ ^ (m / 2) :=
      pow_le_pow_of_le_one (norm_nonneg q) hq.le (by omega)
    split_ifs
    · calc ‖a * q ^ ((m + 1) / 2) + l * q ^ m‖
          ≤ ‖a * q ^ ((m + 1) / 2)‖ + ‖l * q ^ m‖ := norm_add_le _ _
        _ = ‖a‖ * ‖q‖ ^ ((m + 1) / 2) + ‖l‖ * ‖q‖ ^ m := by
              rw [norm_mul, norm_mul, norm_pow, norm_pow]
        _ ≤ ‖a‖ * ‖q‖ ^ (m / 2) + ‖l‖ * ‖q‖ ^ (m / 2) := by
              nlinarith [norm_nonneg a, norm_nonneg l]
        _ ≤ (‖a‖ + ‖b‖ + ‖l‖) * ‖q‖ ^ (m / 2) := by
              nlinarith [norm_nonneg b, pow_nonneg (norm_nonneg q) (m / 2)]
    · calc ‖b * q ^ (m / 2) + l * q ^ m‖
          ≤ ‖b * q ^ (m / 2)‖ + ‖l * q ^ m‖ := norm_add_le _ _
        _ = ‖b‖ * ‖q‖ ^ (m / 2) + ‖l‖ * ‖q‖ ^ m := by
              rw [norm_mul, norm_mul, norm_pow, norm_pow]
        _ ≤ ‖b‖ * ‖q‖ ^ (m / 2) + ‖l‖ * ‖q‖ ^ (m / 2) := by
              nlinarith [norm_nonneg l]
        _ ≤ (‖a‖ + ‖b‖ + ‖l‖) * ‖q‖ ^ (m / 2) := by
              nlinarith [norm_nonneg a, pow_nonneg (norm_nonneg q) (m / 2)]
  have hu_sum : Summable (fun n : ℕ => ‖u (n + 1)‖) := by
    have hdom := ((summable_nat_add_iff 1).mpr
      (summable_pow_half (norm_nonneg q) hq)).mul_left (‖a‖ + ‖b‖ + ‖l‖)
    exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => hu_bound (n + 1)) hdom
  have hu_tend0 : Filter.Tendsto (fun n : ℕ => u (n + 1)) Filter.atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact hu_sum.tendsto_atTop_zero
  -- Define X m and prove the 3-term recurrence X m = X (m + 1) + u (m + 1) * X (m + 2)
  let X : ℕ → ℂ := fun m => ch6P (a * q ^ ((m + 1) / 2)) (b * q ^ (m / 2)) (l * q ^ m) q
  have hX0 : X 0 = ch6P a b l q := by dsimp [X]; simp
  have hX1 : X 1 = ch6P (a * q) b (l * q) q := by dsimp [X]; simp
  have hX_rec : ∀ m : ℕ, X m = X (m + 1) + u (m + 1) * X (m + 2) := by
    intro m
    have hbm : ∀ (j k : ℕ), 1 + (b * q ^ j) * q ^ (k + 1) ≠ 0 := by
      intro j k
      rw [show (b * q ^ j) * q ^ (k + 1) = b * q ^ ((j + k) + 1) by
        rw [mul_assoc, ← pow_add]; ring_nf]
      exact hb (j + k)
    rcases Nat.even_or_odd' m with ⟨j, rfl | rfl⟩
    · have hrec := (lemma_6_2_2_i (a * q ^ j) (b * q ^ j) (l * q ^ (2 * j)) q hq (hbm j)).2
      dsimp [X, u, ch6MainNum]
      have hd0 : (2 * j + 1) / 2 = j := by omega
      have hd1 : (2 * j) / 2 = j := by omega
      have hd2 : (2 * j + 1 + 1) / 2 = j + 1 := by omega
      have hd3 : (2 * j + 2 + 1) / 2 = j + 1 := by omega
      have hodd : (2 * j + 1) % 2 = 1 := by omega
      rw [hd0, hd1, hd2, hd3, if_pos hodd]
      have ha1 : a * q ^ (j + 1) = a * q ^ j * q := by rw [pow_succ]; ring
      have hb1 : b * q ^ (j + 1) = b * q ^ j * q := by rw [pow_succ]; ring
      have hl1 : l * q ^ (2 * j + 1) = l * q ^ (2 * j) * q := by rw [pow_succ]; ring
      have hl2 : l * q ^ (2 * j + 2) = l * q ^ (2 * j) * q ^ 2 := by
        rw [pow_add]; ring
      rw [ha1, hb1, hl1, hl2]
      exact hrec
    · have hrec :=
        (lemma_6_2_2_ii (a * q ^ (j + 1)) (b * q ^ j) (l * q ^ (2 * j + 1)) q hq (hbm j)).2
      dsimp [X, u, ch6MainNum]
      have hd0 : (2 * j + 1 + 1) / 2 = j + 1 := by omega
      have hd1 : (2 * j + 1) / 2 = j := by omega
      have hd2 : (2 * j + 1 + 1 + 1) / 2 = j + 1 := by omega
      have hd3 : (2 * j + 1 + 2 + 1) / 2 = j + 2 := by omega
      have hev : ¬ ((2 * j + 1 + 1) % 2 = 1) := by omega
      rw [hd0, hd1, hd2, hd3, if_neg hev]
      have ha2 : a * q ^ (j + 2) = a * q ^ (j + 1) * q := by rw [pow_succ]; ring
      have hb1 : b * q ^ (j + 1) = b * q ^ j * q := by rw [pow_succ]; ring
      have hl2 : l * q ^ (2 * j + 1 + 1) = l * q ^ (2 * j + 1) * q := by rw [pow_succ]; ring
      have hl3 : l * q ^ (2 * j + 1 + 2) = l * q ^ (2 * j + 1) * q ^ 2 := by
        rw [pow_add]; ring
      rw [ha2, hb1, hl2, hl3]
      exact hrec
  -- Continuant backward-recurrence identity for A_n and B_n
  have hcont_id : ∀ n : ℕ,
      let s := ch6Continuants u d n
      X 0 = s.1.2 * X (n + 1) + u (n + 1) * s.1.1 * X (n + 2) ∧
      X 1 = s.2.2 * X (n + 1) + u (n + 1) * s.2.1 * X (n + 2) := by
    intro n
    induction n with
    | zero =>
      dsimp [ch6Continuants, d]
      refine ⟨?_, by ring⟩
      have h0 := hX_rec 0
      linear_combination h0
    | succ n ih =>
      dsimp [ch6Continuants, d] at ih ⊢
      have hn1 := hX_rec (n + 1)
      refine ⟨?_, ?_⟩
      · linear_combination ih.1 + (ch6Continuants u d n).1.2 * hn1
      · linear_combination ih.2 + (ch6Continuants u d n).2.2 * hn1
  -- Convergence of X m -> 1, A_n -> X 0, and B_n -> X 1
  have hX_tend1 : Filter.Tendsto X Filter.atTop (nhds 1) := by
    have hP := tendsto_qPochInf_shifted b q hq
    have hGm := tendsto_ch6G_shifted a b l q hq hb
    have hmul := hP.mul hGm
    rw [mul_one] at hmul
    exact hmul
  obtain ⟨LA, hA2, hA1⟩ := continuant_pair_converges hu_sum
    (fun n => (ch6Continuants u d n).1) (fun _ => rfl)
  obtain ⟨LB, hB2, hB1⟩ := continuant_pair_converges hu_sum
    (fun n => (ch6Continuants u d n).2) (fun _ => rfl)
  have hXn1 : Filter.Tendsto (fun n : ℕ => X (n + 1)) Filter.atTop (nhds 1) :=
    (Filter.tendsto_add_atTop_iff_nat 1).mpr hX_tend1
  have hXn2 : Filter.Tendsto (fun n : ℕ => X (n + 2)) Filter.atTop (nhds 1) :=
    (Filter.tendsto_add_atTop_iff_nat 2).mpr hX_tend1
  have hLA_eq : LA = X 0 := by
    have hrhs := (hA2.mul hXn1).add ((hu_tend0.mul hA1).mul hXn2)
    have hsimp : LA * 1 + 0 * LA * 1 = LA := by ring
    rw [hsimp] at hrhs
    have hlhs : Filter.Tendsto (fun _ : ℕ => X 0) Filter.atTop (nhds (X 0)) :=
      tendsto_const_nhds
    have hcongr : (fun _ : ℕ => X 0) =
        fun n : ℕ => (ch6Continuants u d n).1.2 * X (n + 1) +
          u (n + 1) * (ch6Continuants u d n).1.1 * X (n + 2) := by
      ext n; exact (hcont_id n).1
    rw [hcongr] at hlhs
    exact tendsto_nhds_unique hrhs hlhs
  have hLB_eq : LB = X 1 := by
    have hrhs := (hB2.mul hXn1).add ((hu_tend0.mul hB1).mul hXn2)
    have hsimp : LB * 1 + 0 * LB * 1 = LB := by ring
    rw [hsimp] at hrhs
    have hlhs : Filter.Tendsto (fun _ : ℕ => X 1) Filter.atTop (nhds (X 1)) :=
      tendsto_const_nhds
    have hcongr : (fun _ : ℕ => X 1) =
        fun n : ℕ => (ch6Continuants u d n).2.2 * X (n + 1) +
          u (n + 1) * (ch6Continuants u d n).2.1 * X (n + 2) := by
      ext n; exact (hcont_id n).2
    rw [hcongr] at hlhs
    exact tendsto_nhds_unique hrhs hlhs
  rw [hLA_eq, hX0] at hA2
  rw [hLB_eq, hX1] at hB2
  have hP_ne : qPochInf (-b * q) q ≠ 0 := qPochInf_neg_ne_zero hq hb
  have hX0_ne : ch6P a b l q ≠ 0 := mul_ne_zero hP_ne hG
  dsimp [ch6HasCF]
  refine ⟨hA2.eventually_ne hX0_ne, ?_⟩
  have hquot := (hB2.div hA2 hX0_ne).const_mul (1 : ℂ)
  have hval : (1 : ℂ) * (ch6P (a * q) b (l * q) q / ch6P a b l q) =
      ch6G (a * q) b (l * q) q / ch6G a b l q := by
    rw [one_mul]
    dsimp [ch6P]
    exact mul_div_mul_left _ _ hP_ne
  rwa [hval] at hquot
