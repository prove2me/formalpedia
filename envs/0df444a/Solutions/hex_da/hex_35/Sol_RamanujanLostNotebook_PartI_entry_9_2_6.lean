-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_9_2_6
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-11T18:12:23.670532+00:00
-- url     : https://prove2.me/submissions/d8989900-066a-459c-9429-1a155f6d8517

import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_4b.hex_bd.Def_RNotes_PartI_Chapter09_Entry_9_2_1
import Definitions.hex_37.hex_4b.Def_RNotes_PartII_Chapter01_Entry_1_4_3
import Definitions.hex_80.hex_7b.Def_RNotes_PartII_Chapter01_Entry_1_7_3
import Definitions.hex_33.hex_a8.Def_RNotes_Foundation_AnalyticQBinomial
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_9_2_6`

Title: Product times a triangular series.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 9, Entry 9.2.6, p. 226.
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
namespace RamanujanLostNotebook.PartI

open Filter
open scoped Topology

noncomputable def e926L (q x : ℂ) : ℂ :=
  ∑' n : ℕ, (-1 : ℂ) ^ n * x ^ n * q ^ (n * (n + 1) / 2) / qPoch (-x) q (n + 1)
noncomputable def e926Rt (q x : ℂ) (n : ℕ) : ℂ :=
  x ^ (n + 1) * q ^ ((n + 1) ^ 2) / (qPoch (q ^ 2) (q ^ 2) n * (1 + x * q ^ (2 * n)))
noncomputable def e926R (q x : ℂ) : ℂ := ∑' n, e926Rt q x n
noncomputable def e926P (q x : ℂ) : ℂ := qPochInf ((-x) * q) (q ^ 2)
noncomputable def e926D (q x : ℂ) : ℂ := x * q * e926P q x * e926L q x - e926R q x
noncomputable def e926c (q a : ℂ) : ℕ → ℂ
  | 0 => 1
  | N + 1 => e926c q a N * ((a * q ^ (2 * N)) ^ 2 * q / (1 + a * q ^ (2 * N)))

theorem e926_hPoch (x r : ℂ) (n : ℕ) :
    qPoch x r n = RNotes.Upstream.finiteQPoch x r n := by
  rw [qPoch, RNotes.finiteQPoch_eq_prod_range]

theorem e926_poch_ne (q x : ℂ) (hx : ∀ k : ℕ, 1 + x * q ^ k ≠ 0) (n : ℕ) :
    qPoch (-x) q (n + 1) ≠ 0 := by
  rw [e926_hPoch]
  apply RNotes.finiteQPoch_ne_zero_of_factors
  intro k
  rw [RNotes.qPochhammerFactor]
  simpa [neg_mul, sub_neg_eq_add] using hx k

theorem e926_poch2_ne (q : ℂ) (hq : ‖q‖ < 1) (n : ℕ) :
    qPoch (q ^ 2) (q ^ 2) n ≠ 0 := by
  rw [e926_hPoch]
  apply RNotes.finiteQPoch_ne_zero_of_norm_lt_one
  · rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  · rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)

theorem e926_L_summable (q x : ℂ) (hq : ‖q‖ < 1) (hx : ∀ k : ℕ, 1 + x * q ^ k ≠ 0) :
    Summable (fun n : ℕ =>
      (-1 : ℂ) ^ n * x ^ n * q ^ (n * (n + 1) / 2) / qPoch (-x) q (n + 1)) := by
  set f : ℕ → ℂ := fun n =>
    (-1 : ℂ) ^ n * x ^ n * q ^ (n * (n + 1) / 2) / qPoch (-x) q (n + 1) with hf
  set g : ℕ → ℂ := fun n => (-x) * q ^ (n + 1) / (1 + x * q ^ (n + 1)) with hg
  have hratio : ∀ n, qPoch (-x) q (n + 2) = qPoch (-x) q (n + 1) * (1 + x * q ^ (n + 1)) := by
    intro n
    rw [e926_hPoch (-x) q (n + 2), e926_hPoch (-x) q (n + 1),
      RNotes.Upstream.finiteQPoch_succ]
    ring
  have hrec : ∀ n, f (n + 1) = f n * g n := by
    intro n
    simp only [hf, hg]
    rw [hratio n]
    have htri : (n + 1) * (n + 1 + 1) / 2 = n * (n + 1) / 2 + (n + 1) :=
      RNotes.PartI.Chapter09.Entry_9_2_1.triangle_succ n
    have hfac := hx (n + 1)
    have hne := e926_poch_ne q x hx n
    field_simp [hne, hfac]
    rw [htri, pow_add]
    ring
  have hg0 : Tendsto g atTop (𝓝 0) := by
    have hq0 : Tendsto (fun n : ℕ => q ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq
    have hnum : Tendsto (fun n : ℕ => (-x) * q ^ (n + 1)) atTop (𝓝 0) := by
      have h : Tendsto (fun n : ℕ => q ^ n * (-x) * q) atTop (𝓝 0) := by
        simpa using Tendsto.mul_const q (Tendsto.mul_const (-x) hq0)
      exact h.congr (fun n => by rw [pow_succ]; ring)
    have hden' : Tendsto (fun n : ℕ => 1 + x * q ^ (n + 1)) atTop (𝓝 1) := by
      have h : Tendsto (fun n : ℕ => 1 + q ^ n * x * q) atTop (𝓝 1) := by
        simpa using Tendsto.add (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℂ)) atTop (𝓝 1))
          (Tendsto.mul_const q (Tendsto.mul_const x hq0))
      exact h.congr (fun n => by rw [pow_succ]; ring)
    have hlim : ((0 : ℂ) / 1) = 0 := by norm_num
    have h' : Tendsto (fun n : ℕ => (-x) * q ^ (n + 1) / (1 + x * q ^ (n + 1))) atTop (𝓝 0) := by
      have h := hnum.div hden' one_ne_zero
      rw [hlim] at h
      exact h.congr (fun n => by rw [Pi.div_apply])
    simpa only [hg] using h'
  exact RNotes.PartI.Chapter09.Entry_9_2_1.summable_of_mul_ratio_tendsto_zero hrec hg0

theorem e926_R_summable (q x : ℂ) (hq : ‖q‖ < 1)
    (hx : ∀ n : ℕ, 1 + x * q ^ (2 * n) ≠ 0) :
    Summable (e926Rt q x) := by
  unfold e926Rt
  set f : ℕ → ℂ := fun n =>
    x ^ (n + 1) * q ^ ((n + 1) ^ 2) / (qPoch (q ^ 2) (q ^ 2) n * (1 + x * q ^ (2 * n))) with hf
  set g : ℕ → ℂ := fun n => x * q ^ (2 * n + 3) * (1 + x * q ^ (2 * n)) /
    ((1 - q ^ (2 * n + 2)) * (1 + x * q ^ (2 * n + 2))) with hg
  have hratio : ∀ n, qPoch (q ^ 2) (q ^ 2) (n + 1) =
      qPoch (q ^ 2) (q ^ 2) n * (1 - q ^ (2 * n + 2)) := by
    intro n
    rw [e926_hPoch (q ^ 2) (q ^ 2) (n + 1), e926_hPoch (q ^ 2) (q ^ 2) n,
      RNotes.Upstream.finiteQPoch_succ]
    have h : q ^ 2 * (q ^ 2) ^ n = q ^ (2 * n + 2) := by
      rw [← pow_mul, ← pow_add]
      congr 1
      ring
    rw [h]
  have hrec : ∀ n, f (n + 1) = f n * g n := by
    intro n
    simp only [hf, hg]
    rw [hratio n]
    have hfac0 : 1 + x * q ^ (2 * n) ≠ 0 := hx n
    have hfac1 : 1 + x * q ^ (2 * n + 2) ≠ 0 := by
      have := hx (n + 1)
      rwa [show 2 * (n + 1) = 2 * n + 2 by ring] at this
    have hneq : (1 - q ^ (2 * n + 2)) ≠ 0 := by
      intro h
      have h' : q ^ (2 * n + 2) = 1 := by linear_combination -h
      have hnorm : ‖q ^ (2 * n + 2)‖ = 1 := by rw [h', norm_one]
      rw [norm_pow] at hnorm
      have hlt : ‖q‖ ^ (2 * n + 2) < 1 :=
        pow_lt_one₀ (norm_nonneg q) hq (by omega)
      linarith
    rw [show 2 * (n + 1) = 2 * n + 2 by ring]
    have hsq : (n + 2) ^ 2 = (n + 1) ^ 2 + (2 * n + 3) := by ring
    rw [hsq, pow_add]
    field_simp [e926_poch2_ne q hq n, hfac0, hfac1, hneq]
    ring
  have hg0 : Tendsto g atTop (𝓝 0) := by
    have hq0 : Tendsto (fun n : ℕ => q ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq
    have h2n : Tendsto (fun n : ℕ => q ^ (2 * n)) atTop (𝓝 0) := by
      have hq2 : ‖q ^ 2‖ < 1 := by
        rw [norm_pow]
        exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
      have h := tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq2
      simpa [pow_mul] using h
    have hnum1 : Tendsto (fun n : ℕ => x * q ^ (2 * n + 3)) atTop (𝓝 0) := by
      have h : Tendsto (fun n : ℕ => q ^ (2 * n) * (x * q ^ 3)) atTop (𝓝 0) := by
        simpa using Tendsto.mul_const (x * q ^ 3) h2n
      exact h.congr (fun n => by rw [pow_add]; ring)
    have hnum2 : Tendsto (fun n : ℕ => 1 + x * q ^ (2 * n)) atTop (𝓝 1) := by
      have h : Tendsto (fun n : ℕ => 1 + q ^ (2 * n) * x) atTop (𝓝 1) := by
        simpa using Tendsto.add (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℂ)) atTop (𝓝 1))
          (Tendsto.mul_const x h2n)
      exact h.congr (fun n => by ring)
    have h2n2 : Tendsto (fun n : ℕ => q ^ (2 * n + 2)) atTop (𝓝 0) := by
      have h : Tendsto (fun n : ℕ => q ^ (2 * n) * q ^ 2) atTop (𝓝 0) := by
        simpa using Tendsto.mul_const (q ^ 2) h2n
      exact h.congr (fun n => by rw [pow_add])
    have hden1 : Tendsto (fun n : ℕ => 1 - q ^ (2 * n + 2)) atTop (𝓝 1) := by
      simpa using Tendsto.sub (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℂ)) atTop (𝓝 1)) h2n2
    have hden2 : Tendsto (fun n : ℕ => 1 + x * q ^ (2 * n + 2)) atTop (𝓝 1) := by
      have h : Tendsto (fun n : ℕ => 1 + q ^ (2 * n + 2) * x) atTop (𝓝 1) := by
        simpa using Tendsto.add (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℂ)) atTop (𝓝 1))
          (Tendsto.mul_const x h2n2)
      exact h.congr (fun n => by ring)
    have hnum : Tendsto (fun n : ℕ => x * q ^ (2 * n + 3) * (1 + x * q ^ (2 * n))) atTop (𝓝 0) := by
      simpa using hnum1.mul hnum2
    have hden : Tendsto (fun n : ℕ => (1 - q ^ (2 * n + 2)) * (1 + x * q ^ (2 * n + 2))) atTop (𝓝 1) := by
      simpa using hden1.mul hden2
    have hlim : ((0 : ℂ) / 1) = 0 := by norm_num
    have h' : Tendsto (fun n : ℕ => x * q ^ (2 * n + 3) * (1 + x * q ^ (2 * n)) /
        ((1 - q ^ (2 * n + 2)) * (1 + x * q ^ (2 * n + 2)))) atTop (𝓝 0) := by
      have h := hnum.div hden one_ne_zero
      rw [hlim] at h
      exact h.congr (fun n => by rw [Pi.div_apply])
    simpa only [hg] using h'
  exact RNotes.PartI.Chapter09.Entry_9_2_1.summable_of_mul_ratio_tendsto_zero hrec hg0

theorem e926_mult (q c : ℂ) (hq : ‖q‖ < 1) :
    Multipliable (fun k : ℕ => 1 - c * (q ^ 2) ^ k) := by
  have hq2 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hsum : Summable (fun k : ℕ => ‖-(c * (q ^ 2) ^ k)‖) :=
    ((summable_geometric_of_lt_one (norm_nonneg _) hq2).mul_left ‖c‖).congr
      (fun k => by simp only [norm_neg, norm_mul, norm_pow])
  simpa only [sub_eq_add_neg] using multipliable_one_add_of_summable hsum

theorem e926_poch_shift (q x : ℂ) (m : ℕ) :
    qPoch (-x) q (m + 1) = (1 + x) * qPoch (-(x * q)) q m := by
  rw [qPoch, qPoch, Finset.prod_range_succ', mul_comm]
  congr 1
  · ring
  · exact Finset.prod_congr rfl (fun k _ => by ring)

theorem e926_L_rec (q x : ℂ) (hq : ‖q‖ < 1) (hx : ∀ k : ℕ, 1 + x * q ^ k ≠ 0) :
    (1 + x) * e926L q x + x * q * e926L q (x * q) = 1 := by
  have hxq : ∀ k : ℕ, 1 + x * q * q ^ k ≠ 0 := fun k => by
    have := hx (k + 1)
    rwa [pow_succ, mul_comm (q ^ k) q, ← mul_assoc] at this
  have h1x : (1 : ℂ) + x ≠ 0 := by simpa using hx 0
  set f : ℕ → ℂ := fun n =>
    (-1 : ℂ) ^ n * x ^ n * q ^ (n * (n + 1) / 2) / qPoch (-x) q (n + 1)
  set g : ℕ → ℂ := fun n =>
    (-1 : ℂ) ^ n * (x * q) ^ n * q ^ (n * (n + 1) / 2) / qPoch (-(x * q)) q (n + 1)
  have hf : Summable f := e926_L_summable q x hq hx
  have hg : Summable g := e926_L_summable q (x * q) hq hxq
  have hshift : ∀ n, (1 + x) * f (n + 1) + x * q * g n = 0 := by
    intro n
    have hPm : qPoch (-(x * q)) q (n + 1) ≠ 0 := e926_poch_ne q (x * q) hxq n
    simp only [f, g]
    rw [e926_poch_shift q x (n + 1),
      RNotes.PartI.Chapter09.Entry_9_2_1.triangle_succ]
    field_simp
    ring
  have h0 : (1 + x) * f 0 = 1 := by
    simp only [f]
    rw [e926_poch_shift q x 0]
    simp [qPoch, h1x]
  have hs1 := ((summable_nat_add_iff 1).2 hf).mul_left (1 + x)
  calc (1 + x) * e926L q x + x * q * e926L q (x * q)
      = (1 + x) * f 0 + ∑' n, ((1 + x) * f (n + 1) + x * q * g n) := by
        rw [Summable.tsum_add hs1 (hg.mul_left _), tsum_mul_left, tsum_mul_left,
          show e926L q x = ∑' n, f n from rfl, show e926L q (x * q) = ∑' n, g n from rfl,
          hf.tsum_eq_zero_add]
        ring
    _ = 1 := by rw [tsum_congr hshift, tsum_zero, h0]; ring

theorem e926_L_rec2 (q x : ℂ) (hq : ‖q‖ < 1) (hx : ∀ k : ℕ, 1 + x * q ^ k ≠ 0) :
    (1 + x) * (1 + x * q) * e926L q x = 1 + x ^ 2 * q ^ 3 * e926L q (x * q ^ 2) := by
  have h1 := e926_L_rec q x hq hx
  have h2 := e926_L_rec q (x * q) hq (fun k => by
    have := hx (k + 1)
    rwa [pow_succ, mul_comm (q ^ k) q, ← mul_assoc] at this)
  rw [show x * q * q = x * q ^ 2 by ring] at h2
  linear_combination (1 + x * q) * h1 - x * q * h2

theorem e926_P_split (q x : ℂ) (hq : ‖q‖ < 1) :
    e926P q x = (1 + x * q) * e926P q (x * q ^ 2) := by
  unfold e926P qPochInf
  rw [tprod_eq_zero_mul' ((e926_mult q (-(x * q ^ 2) * q) hq).congr (fun k => by ring))]
  congr 1
  · ring
  · exact tprod_congr (fun k => by ring)

theorem e926_euler (q x : ℂ) (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ => x ^ (n + 1) * q ^ ((n + 1) ^ 2) / qPoch (q ^ 2) (q ^ 2) n)
      (x * q * e926P q (x * q ^ 2)) := by
  have hq2 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hE : HasSum (RNotes.PartII.Chapter01.Entry_1_7_3.eulerProductTerm (q ^ 2) (-(x * q ^ 3)))
      (RNotes.qPochhammerInfinity (-(x * q ^ 3)) (q ^ 2)) := by
    rw [← RNotes.PartII.Chapter01.Entry_1_7_3.eulerProductSeries_eq_product _ _ hq2]
    exact (RNotes.PartII.Chapter01.Entry_1_7_3.eulerProductTerm_summable _ _ hq2).hasSum
  have hmain := hE.mul_left (x * q)
  have hsum_eq : x * q * e926P q (x * q ^ 2) =
      (x * q) * RNotes.qPochhammerInfinity (-(x * q ^ 3)) (q ^ 2) := by
    unfold e926P qPochInf RNotes.qPochhammerInfinity RNotes.qPochhammerFactor
    congr 1
    exact tprod_congr (fun k => by ring)
  rw [hsum_eq]
  refine hmain.congr_fun (fun n => ?_)
  have hT : (q ^ 2) ^ RNotes.PartII.Chapter01.Entry_1_6_1.backwardTriangular n =
      q ^ (n * (n - 1)) := by
    rw [RNotes.PartII.Chapter01.Entry_1_6_1.backwardTriangular, ← pow_mul,
      Nat.two_mul_div_two_of_even (Nat.even_mul_pred_self n)]
  have hpow : q ^ ((n + 1) ^ 2) = q * (q ^ 3) ^ n * q ^ (n * (n - 1)) := by
    have hE : (n + 1) ^ 2 = n * (n - 1) + 3 * n + 1 := by
      cases n with
      | zero => rfl
      | succ m => simp only [Nat.add_sub_cancel]; ring
    rw [hE, pow_add, pow_add, pow_mul]
    ring
  have hneg : (-1 : ℂ) ^ n * (-(x * q ^ 3)) ^ n = (x * q ^ 3) ^ n := by
    rw [← mul_pow]
    congr 1
    ring
  rw [RNotes.PartII.Chapter01.Entry_1_7_3.eulerProductTerm, hT, hneg, hpow,
    RNotes.finiteQPoch_eq_prod_range, qPoch]
  ring

theorem e926_R_rec (q x : ℂ) (hq : ‖q‖ < 1)
    (hx : ∀ n : ℕ, 1 + x * q ^ (2 * n) ≠ 0) :
    (1 + x) * e926R q x = x * q * e926P q (x * q ^ 2) + x ^ 2 * q * e926R q (x * q ^ 2) := by
  have hx2 : ∀ n : ℕ, 1 + x * q ^ 2 * q ^ (2 * n) ≠ 0 := fun n => by
    have := hx (n + 1)
    rwa [show 2 * (n + 1) = 2 + 2 * n by ring, pow_add, ← mul_assoc] at this
  have hR := e926_R_summable q x hq hx
  have hE := e926_euler q x hq
  set T : ℕ → ℂ := fun n =>
    (1 + x) * e926Rt q x n - x ^ (n + 1) * q ^ ((n + 1) ^ 2) / qPoch (q ^ 2) (q ^ 2) n
  have hT : Summable T := (hR.mul_left (1 + x)).sub hE.summable
  have h0 : T 0 = 0 := by
    have h1x : (1 : ℂ) + x ≠ 0 := by simpa using hx 0
    simp only [T, e926Rt, qPoch, Finset.range_zero, Finset.prod_empty]
    norm_num
    rw [mul_div_assoc', mul_div_cancel_left₀ _ h1x, sub_self]
  have hstep : ∀ n, T (n + 1) = x ^ 2 * q * e926Rt q (x * q ^ 2) n := by
    intro n
    have hPn := e926_poch2_ne q hq n
    have hf1 : (1 - q ^ 2 * (q ^ 2) ^ n) ≠ 0 := by
      have := e926_poch2_ne q hq (n + 1)
      rw [qPoch, Finset.prod_range_succ] at this
      exact right_ne_zero_of_mul this
    have ha := hx (n + 1)
    have hb := hx2 n
    simp only [T, e926Rt]
    rw [show qPoch (q ^ 2) (q ^ 2) (n + 1) =
        qPoch (q ^ 2) (q ^ 2) n * (1 - q ^ 2 * (q ^ 2) ^ n) by
      rw [qPoch, qPoch, Finset.prod_range_succ]]
    field_simp
    ring
  have hs1 : ∑' n, T n = (1 + x) * e926R q x - x * q * e926P q (x * q ^ 2) := by
    rw [(hR.mul_left (1 + x)).tsum_sub hE.summable, tsum_mul_left, hE.tsum_eq]
    rfl
  have hs2 : ∑' n, T n = x ^ 2 * q * e926R q (x * q ^ 2) := by
    rw [hT.tsum_eq_zero_add, h0, zero_add, tsum_congr hstep, tsum_mul_left]
    rfl
  linear_combination hs1.symm.trans hs2

theorem e926_D_rec (q x : ℂ) (hq : ‖q‖ < 1) (hx : ∀ k : ℕ, 1 + x * q ^ k ≠ 0) :
    (1 + x) * e926D q x = x ^ 2 * q * e926D q (x * q ^ 2) := by
  have hL := e926_L_rec2 q x hq hx
  have hR := e926_R_rec q x hq (fun n => hx (2 * n))
  unfold e926D
  rw [e926_P_split q x hq]
  linear_combination (x * q * e926P q (x * q ^ 2)) * hL - hR

theorem e926_iter (q a : ℂ) (hq : ‖q‖ < 1) (hx : ∀ k : ℕ, 1 + a * q ^ k ≠ 0) (N : ℕ) :
    e926D q a = e926c q a N * e926D q (a * q ^ (2 * N)) := by
  induction N with
  | zero => simp [e926c]
  | succ N ih =>
    have hrec := e926_D_rec q (a * q ^ (2 * N)) hq (fun k => by
      have := hx (2 * N + k)
      rwa [pow_add, ← mul_assoc] at this)
    rw [show a * q ^ (2 * N) * q ^ 2 = a * q ^ (2 * (N + 1)) by ring] at hrec
    rw [ih]
    simp only [e926c]
    rw [mul_assoc]
    congr 1
    rw [div_mul_eq_mul_div, eq_div_iff (hx (2 * N))]
    linear_combination hrec

theorem e926_xN_tendsto (q a : ℂ) (hq : ‖q‖ < 1) :
    Tendsto (fun N : ℕ => a * q ^ (2 * N)) atTop (𝓝 0) := by
  have hq2 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  simpa [pow_mul] using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq2).const_mul a

theorem e926_c_tendsto (q a : ℂ) (hq : ‖q‖ < 1) :
    Tendsto (e926c q a) atTop (𝓝 0) := by
  have h2 := e926_xN_tendsto q a hq
  have hnum : Tendsto (fun N : ℕ => (a * q ^ (2 * N)) ^ 2 * q) atTop (𝓝 0) := by
    simpa using (h2.pow 2).mul_const q
  have hden : Tendsto (fun N : ℕ => 1 + a * q ^ (2 * N)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add h2
  have hg : Tendsto (fun N : ℕ => (a * q ^ (2 * N)) ^ 2 * q / (1 + a * q ^ (2 * N))) atTop (𝓝 0) := by
    have hlim : ((0 : ℂ) / 1) = 0 := by norm_num
    have h := hnum.div hden one_ne_zero
    rw [hlim] at h
    exact h.congr (fun N => by rw [Pi.div_apply])
  exact (RNotes.PartI.Chapter09.Entry_9_2_1.summable_of_mul_ratio_tendsto_zero
    (f := e926c q a) (fun N => rfl) hg).tendsto_atTop_zero

theorem e926_one_add_ge (q x : ℂ) (hq : ‖q‖ < 1) (hx : ‖x‖ ≤ 1 / 4) (k : ℕ) :
    (1 / 2 : ℝ) ≤ ‖1 + x * q ^ k‖ := by
  have hk : ‖x * q ^ k‖ ≤ 1 / 4 := by
    rw [norm_mul, norm_pow]
    nlinarith [pow_le_one₀ (norm_nonneg q) hq.le (n := k), norm_nonneg x,
      pow_nonneg (norm_nonneg q) k]
  have h := norm_sub_norm_le (1 : ℂ) (-(x * q ^ k))
  rw [norm_one, norm_neg, sub_neg_eq_add] at h
  linarith

theorem e926_L_bound (q x : ℂ) (hq : ‖q‖ < 1) (hx : ‖x‖ ≤ 1 / 4) :
    ‖e926L q x‖ ≤ 4 := by
  have hP : ∀ n : ℕ, ‖(qPoch (-x) q (n + 1))⁻¹‖ ≤ 2 ^ (n + 1) := by
    intro n
    have hlow : (1 / 2 : ℝ) ^ (n + 1) ≤ ‖qPoch (-x) q (n + 1)‖ := by
      rw [qPoch, norm_prod]
      calc (1 / 2 : ℝ) ^ (n + 1) = ∏ _k ∈ Finset.range (n + 1), (1 / 2 : ℝ) := by simp
        _ ≤ _ := Finset.prod_le_prod (fun _ _ => by norm_num) (fun k _ => by
              simpa [neg_mul, sub_neg_eq_add] using e926_one_add_ge q x hq hx k)
    calc ‖(qPoch (-x) q (n + 1))⁻¹‖ = (‖qPoch (-x) q (n + 1)‖)⁻¹ := norm_inv _
      _ ≤ ((1 / 2 : ℝ) ^ (n + 1))⁻¹ := inv_anti₀ (by positivity) hlow
      _ = 2 ^ (n + 1) := by rw [one_div, inv_pow, inv_inv]
  refine tsum_of_norm_bounded (g := fun n : ℕ => 2 * (1 / 2 : ℝ) ^ n) (a := 4) ?_ (fun n => ?_)
  · have h := hasSum_geometric_two.mul_left (2 : ℝ)
    rw [show (2 : ℝ) * 2 = 4 by norm_num] at h
    exact h
  · simp only [e926L, norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      div_eq_mul_inv, norm_inv]
    have h1 : ‖x‖ ^ n ≤ (1 / 4) ^ n := pow_le_pow_left₀ (norm_nonneg _) hx _
    have h2 : ‖q‖ ^ (n * (n + 1) / 2) ≤ 1 := pow_le_one₀ (norm_nonneg _) hq.le
    have h3 : ‖qPoch (-x) q (n + 1)‖⁻¹ ≤ 2 ^ (n + 1) := by
      simpa [norm_inv] using hP n
    have hmain : ‖x‖ ^ n * ‖q‖ ^ (n * (n + 1) / 2) * ‖qPoch (-x) q (n + 1)‖⁻¹
        ≤ (1 / 4) ^ n * 1 * 2 ^ (n + 1) := by gcongr
    have harith : (1 / 4) ^ n * 1 * 2 ^ (n + 1) = 2 * (2 : ℝ)⁻¹ ^ n := by
      rw [pow_succ, ← mul_assoc, mul_one, ← mul_pow]
      have hhalf : (1 / 4 : ℝ) * 2 = (2 : ℝ)⁻¹ := by norm_num
      rw [hhalf]
      ring
    exact hmain.trans harith.le

theorem e926_R_bound (q x : ℂ) (hq : ‖q‖ < 1) (C : ℝ)
    (hC : ∀ n, ‖(qPoch (q ^ 2) (q ^ 2) n)⁻¹‖ ≤ C) (hx : ‖x‖ ≤ 1 / 4) :
    ‖e926R q x‖ ≤ 4 * C := by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have hd : ∀ n : ℕ, ‖(1 + x * q ^ (2 * n))⁻¹‖ ≤ 2 := by
    intro n
    calc ‖(1 + x * q ^ (2 * n))⁻¹‖ = (‖1 + x * q ^ (2 * n)‖)⁻¹ := norm_inv _
      _ ≤ (1 / 2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) (e926_one_add_ge q x hq hx (2 * n))
      _ = 2 := by norm_num
  have h1 : ∀ n : ℕ, ‖x‖ ^ (n + 1) ≤ (1 / 2) ^ n := by
    intro n
    exact (pow_le_pow_left₀ (norm_nonneg _) (hx.trans (by norm_num)) _).trans
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ n))
  refine tsum_of_norm_bounded (g := fun n : ℕ => 2 * C * (1 / 2 : ℝ) ^ n) (a := 4 * C) ?_ (fun n => ?_)
  · have h := hasSum_geometric_two.mul_left (2 * C)
    rw [show (2 * C : ℝ) * 2 = 4 * C by ring] at h
    exact h
  · simp only [e926R, e926Rt, norm_div, norm_mul, norm_pow, div_eq_mul_inv, mul_inv, norm_inv]
    have h2 : ‖q‖ ^ ((n + 1) ^ 2) ≤ 1 := pow_le_one₀ (norm_nonneg _) hq.le
    have h3 : ‖qPoch (q ^ 2) (q ^ 2) n‖⁻¹ ≤ C := by simpa [norm_inv] using hC n
    have h4 : ‖1 + x * q ^ (2 * n)‖⁻¹ ≤ 2 := by simpa [norm_inv] using hd n
    have h1n : ‖x‖ ^ (n + 1) ≤ (1 / 2) ^ n := h1 n
    have hmain : ‖x‖ ^ (n + 1) * ‖q‖ ^ ((n + 1) ^ 2) *
          (‖qPoch (q ^ 2) (q ^ 2) n‖⁻¹ * ‖1 + x * q ^ (2 * n)‖⁻¹)
        ≤ (1 / 2) ^ n * 1 * (C * 2) := by gcongr
    have harith : (1 / 2) ^ n * 1 * (C * 2) = 2 * C * (1 * (2 : ℝ)⁻¹) ^ n := by
      rw [show (1 / 2 : ℝ) = 1 * 2⁻¹ by norm_num]
      ring
    exact hmain.trans harith.le

theorem e926_P_tendsto (q a : ℂ) (hq : ‖q‖ < 1) :
    Tendsto (fun N : ℕ => e926P q (a * q ^ (2 * N))) atTop (𝓝 1) := by
  have hq2 : ‖q‖ ^ 2 < 1 := pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hxN := e926_xN_tendsto q a hq
  have key := tendsto_tprod_one_add_of_dominated_convergence (𝓕 := atTop)
    (f := fun N k => a * q ^ (2 * N) * q * (q ^ 2) ^ k) (g := fun _ => (0 : ℂ))
    (bound := fun k => ‖a‖ * (‖q‖ ^ 2) ^ k)
    ((summable_geometric_of_lt_one (by positivity) hq2).mul_left _)
    (fun k => by simpa [mul_assoc] using hxN.mul_const (q * (q ^ 2) ^ k))
    (Eventually.of_forall fun N k => by
      simp only [norm_mul, norm_pow]
      have hprod : ‖q‖ ^ (2 * N) * ‖q‖ ≤ 1 := by
        have hqN : ‖q‖ ^ (2 * N) ≤ 1 := pow_le_one₀ (norm_nonneg q) hq.le
        have hq1 : ‖q‖ ≤ 1 := hq.le
        calc ‖q‖ ^ (2 * N) * ‖q‖ ≤ 1 * 1 := by gcongr
          _ = 1 := by ring
      have ha0 : 0 ≤ ‖a‖ := norm_nonneg _
      have hk0 : 0 ≤ (‖q‖ ^ 2) ^ k := pow_nonneg (pow_nonneg (norm_nonneg q) 2) k
      have hmain := mul_le_mul_of_nonneg_left hprod ha0
      nlinarith)
  simp only [add_zero, tprod_one] at key
  exact key.congr (fun N => by unfold e926P qPochInf; exact tprod_congr fun k => by ring)

theorem e926_D_eq_zero (q a : ℂ) (hq : ‖q‖ < 1) (hx : ∀ k : ℕ, 1 + a * q ^ k ≠ 0) :
    e926D q a = 0 := by
  have hq2 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  obtain ⟨C, hC⟩ := RNotes.PartII.Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound
    (q ^ 2) (q ^ 2) hq2 (RNotes.qPochhammerInfinity_ne_zero_of_norm_lt_one _ _ hq2 hq2)
  have hC' : ∀ n, ‖(qPoch (q ^ 2) (q ^ 2) n)⁻¹‖ ≤ C := fun n => by
    rw [qPoch, ← RNotes.finiteQPoch_eq_prod_range]
    exact hC n
  have hsmall : ∀ᶠ N in atTop, ‖a * q ^ (2 * N)‖ ≤ 1 / 4 := by
    have := (e926_xN_tendsto q a hq).norm
    rw [norm_zero] at this
    exact this.eventually (ge_mem_nhds (by norm_num))
  have hPb : ∀ᶠ N in atTop, ‖e926P q (a * q ^ (2 * N))‖ ≤ 2 := by
    have := (e926_P_tendsto q a hq).norm
    rw [norm_one] at this
    exact this.eventually (ge_mem_nhds (by norm_num))
  have hle : ∀ᶠ N in atTop, ‖e926D q a‖ ≤ ‖e926c q a N‖ * (8 + 4 * C) := by
    filter_upwards [hsmall, hPb] with N hN hP
    rw [e926_iter q a hq hx N, norm_mul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    have hL := e926_L_bound q _ hq hN
    have hR := e926_R_bound q _ hq C hC' hN
    unfold e926D
    calc _ ≤ _ := norm_sub_le _ _
      _ ≤ 1 * 1 * 2 * 4 + 4 * C := by
          rw [norm_mul, norm_mul, norm_mul]
          have hN1 : ‖a * q ^ (2 * N)‖ ≤ 1 := hN.trans (by norm_num)
          gcongr
      _ = 8 + 4 * C := by ring
  have hlim : Tendsto (fun N => ‖e926c q a N‖ * (8 + 4 * C)) atTop (𝓝 0) := by
    simpa using (e926_c_tendsto q a hq).norm.mul_const (8 + 4 * C)
  exact norm_le_zero_iff.mp (ge_of_tendsto hlim hle)

end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
open Filter
open scoped Topology
theorem solution (q : ℂ) (a : ℂ) (hq : ‖q‖ < 1)
    (hden : ∀ k : ℕ, 1 + a * q ^ k ≠ 0) :
    Summable (fun n : ℕ => (((((-1 : ℂ) ^ n) * (a ^ n)) * (q ^ ((n * (n + 1)) / 2))) / (qPoch (-a) q (n + 1)))) ∧
    Multipliable (fun k : ℕ => 1 - ((-a) * q) * (q ^ 2) ^ k) ∧
    Summable (fun n : ℕ => (((a ^ (n + 1)) * (q ^ ((n + 1) ^ 2))) / ((qPoch (q ^ 2) (q ^ 2) n) * (1 + (a * (q ^ (2 * n))))))) ∧
    (((a * q) * (qPochInf ((-a) * q) (q ^ 2))) * (∑' n : ℕ, (((((-1 : ℂ) ^ n) * (a ^ n)) * (q ^ ((n * (n + 1)) / 2))) / (qPoch (-a) q (n + 1))))) = (∑' n : ℕ, (((a ^ (n + 1)) * (q ^ ((n + 1) ^ 2))) / ((qPoch (q ^ 2) (q ^ 2) n) * (1 + (a * (q ^ (2 * n))))))) := by
  refine ⟨e926_L_summable q a hq hden, e926_mult q ((-a) * q) hq,
    e926_R_summable q a hq (fun n => hden (2 * n)), ?_⟩
  exact sub_eq_zero.mp (e926_D_eq_zero q a hq hden)

