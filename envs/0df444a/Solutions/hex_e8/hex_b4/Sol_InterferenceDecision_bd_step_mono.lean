-- Prove2me | solution 1 for InterferenceDecision.bd_step_mono
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T07:29:25.328607+00:00
-- url     : https://prove2.me/submissions/9c4c1771-7037-4bc4-8862-3ce8e6b9daab

import Mathlib
import Definitions.hex_3c.hex_94.Def_InterferenceDecision_Platform

open Finset

namespace BSp
open InterferenceDecision

variable {K : ℕ}

/-- extend a Fin-vector to ℕ by 0 -/
def extv (v : Fin (K + 1) → ℝ) (j : ℕ) : ℝ := if h : j < K + 1 then v ⟨j, h⟩ else 0

@[simp] lemma extv_coe (v : Fin (K + 1) → ℝ) (m : Fin (K + 1)) : extv v m = v m := by
  simp [extv, m.isLt]

lemma extv_of_gt (v : Fin (K + 1) → ℝ) (j : ℕ) (hj : K < j) : extv v j = 0 := by
  simp [extv]; omega

lemma sum_fin_eq (g : ℕ → ℝ) : ∑ m : Fin (K + 1), g m = ∑ m ∈ range (K + 1), g m :=
  Fin.sum_univ_eq_sum_range g (K + 1)

/-- natural-index interarrival kernel -/
noncomputable def Mn (lam : ℝ) (t : ℕ → ℝ) (m k : ℕ) : ℝ :=
  if k ≤ m then (∏ κ ∈ Ioc k m, t κ / (lam + t κ)) * (lam / (lam + t k)) else 0

lemma interKernel_eq (P : Platform K) (m k : Fin (K + 1)) :
    P.interKernel m k = Mn P.lam (extv P.tau) m k := by
  unfold Platform.interKernel Mn
  have hle : (k ≤ m) ↔ ((k : ℕ) ≤ m) := Fin.le_iff_val_le_val
  by_cases h : k ≤ m
  · rw [if_pos h, if_pos (hle.1 h), extv_coe]
    congr 1
    refine Finset.prod_bij (fun κ _ => (κ : ℕ)) ?_ ?_ ?_ ?_
    · intro κ hκ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hκ
      simp only [Finset.mem_Ioc]
      exact ⟨hκ.1, hκ.2⟩
    · intro a _ b _ hab; exact Fin.ext hab
    · intro b hb
      simp only [Finset.mem_Ioc] at hb
      refine ⟨⟨b, by omega⟩, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨Fin.lt_def.2 hb.1, Fin.le_iff_val_le_val.2 hb.2⟩
    · intro κ _; simp
  · rw [if_neg h, if_neg (fun h' => h (hle.2 h'))]

section nat
variable (lam : ℝ) (t : ℕ → ℝ)

lemma Mn_gt {m k : ℕ} (h : m < k) : Mn lam t m k = 0 := by
  simp [Mn]; omega

lemma Mn_self (m : ℕ) : Mn lam t m m = lam / (lam + t m) := by
  simp [Mn]

lemma Mn_succ {m k : ℕ} (h : k ≤ m) :
    Mn lam t (m + 1) k = t (m + 1) / (lam + t (m + 1)) * Mn lam t m k := by
  simp only [Mn, if_pos h, if_pos (Nat.le_succ_of_le h), Finset.prod_Ioc_succ_top h]
  ring

lemma Mn_nonneg (hl : 0 < lam) (ht : ∀ j, 0 ≤ t j) (m k : ℕ) : 0 ≤ Mn lam t m k := by
  unfold Mn
  split_ifs
  · apply mul_nonneg
    · apply Finset.prod_nonneg; intro κ _
      exact div_nonneg (ht κ) (by linarith [ht κ])
    · exact div_nonneg hl.le (by linarith [ht k])
  · rfl

lemma Mn_rowsum (hl : 0 < lam) (ht : ∀ j, 0 ≤ t j) (ht0 : t 0 = 0) (m : ℕ) :
    ∑ k ∈ range (m + 1), Mn lam t m k = 1 := by
  induction m with
  | zero => simp [Mn, ht0, hl.ne']
  | succ m ih =>
    rw [Finset.sum_range_succ, Mn_self]
    rw [Finset.sum_congr rfl (fun k hk => Mn_succ lam t (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))),
      ← Finset.mul_sum, ih]
    have : lam + t (m + 1) ≠ 0 := by linarith [ht (m + 1)]
    field_simp
    ring

/-- the telescoping identity behind PASTA -/
lemma pasta_nat (hl : 0 < lam) (ht : ∀ j, 0 ≤ t j) (π a : ℕ → ℝ)
    (ha : ∀ m, lam * a m = lam * π m + π m * t m - π (m + 1) * t (m + 1)) (k : ℕ) :
    ∀ n, ∑ m ∈ range (n + 1), lam * a m * Mn lam t m k =
      if n < k then 0 else lam * π k - lam / (lam + t k) * (π (n + 1) * t (n + 1)) *
        ∏ κ ∈ Ioc k n, t κ / (lam + t κ) := by
  have hpos : ∀ j, lam + t j ≠ 0 := fun j => by linarith [ht j]
  intro n
  induction n with
  | zero =>
    rw [Finset.sum_range_one]
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk
      simp only [Mn_self, lt_irrefl, if_false, Finset.Ioc_self, Finset.prod_empty, mul_one, ha]
      have := hpos 0
      field_simp
      try ring
    · rw [Mn_gt lam t hk, if_pos hk]; ring
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    rcases lt_trichotomy (n + 1) k with h | h | h
    · rw [if_pos (by omega), if_pos h, Mn_gt lam t h]; ring
    · subst h
      rw [if_pos (by omega), if_neg (lt_irrefl _), Mn_self, Finset.Ioc_self, Finset.prod_empty, ha]
      have := hpos (n + 1)
      field_simp
      try ring
    · rw [if_neg (by omega), if_neg (by omega), Mn_succ lam t (by omega),
        Finset.prod_Ioc_succ_top (by omega : k ≤ n)]
      have hn : k ≤ n := by omega
      simp only [Mn, if_pos hn]
      rw [ha]
      have h1 := hpos (n + 1)
      field_simp
      try ring

end nat

lemma bookStep_eq (ν q : Fin (K + 1) → ℝ) (m : Fin (K + 1)) :
    Platform.bookStep ν q m = extv ν m * (1 - extv q m) +
      (if (m : ℕ) = 0 then 0 else extv ν ((m : ℕ) - 1) * extv q ((m : ℕ) - 1)) := by
  unfold Platform.bookStep
  by_cases h : m = 0
  · subst h; simp [extv]
  · have hm : (m : ℕ) ≠ 0 := fun h' => h (Fin.ext h')
    rw [if_neg h, if_neg hm, extv_coe, extv_coe]
    have : ((m - 1 : Fin (K + 1)) : ℕ) = (m : ℕ) - 1 := by
      rw [Fin.coe_sub_one, if_neg h]
    rw [← this, extv_coe, extv_coe]

end BSp


open Finset

namespace BSp
open InterferenceDecision

variable {K : ℕ}

lemma tail_eq (v : Fin (K + 1) → ℝ) (k : Fin (K + 1)) :
    tailSum v k = ∑ i ∈ Ico (k : ℕ) (K + 1), extv v i := by
  unfold tailSum
  rw [Finset.sum_filter]
  have h1 : ∑ a : Fin (K + 1), (if k ≤ a then v a else 0) =
      ∑ a : Fin (K + 1), (fun i : ℕ => if (k : ℕ) ≤ i then extv v i else 0) a :=
    Finset.sum_congr rfl (fun m _ => by simp only [Fin.le_iff_val_le_val, extv_coe])
  rw [h1]
  refine (sum_fin_eq (fun i : ℕ => if (k : ℕ) ≤ i then extv v i else 0)).trans ?_
  rw [← Finset.sum_filter]
  apply Finset.sum_congr
  · ext i; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
  · intro _ _; rfl

/-- Abel-summation comparison -/
lemma abel_mono (n : ℕ) (f μ ν : ℕ → ℝ) (hf : ∀ i, i + 1 < n → f i ≤ f (i + 1))
    (htail : ∀ i, i ≤ n → ∑ k ∈ Ico i n, μ k ≤ ∑ k ∈ Ico i n, ν k)
    (h0 : ∑ k ∈ range n, μ k = ∑ k ∈ range n, ν k) :
    ∑ k ∈ range n, μ k * f k ≤ ∑ k ∈ range n, ν k * f k := by
  have key : ∀ d, d ≤ n → 0 ≤ ∑ k ∈ Ico (n - d) n, (ν k - μ k) * f k -
      f (n - d) * ∑ k ∈ Ico (n - d) n, (ν k - μ k) := by
    intro d
    induction d with
    | zero => intro _; simp
    | succ d ih =>
      intro hd
      have ih := ih (by omega)
      have hlt : n - (d + 1) < n := by omega
      have he : n - (d + 1) + 1 = n - d := by omega
      rw [Finset.sum_eq_sum_Ico_succ_bot hlt, Finset.sum_eq_sum_Ico_succ_bot hlt, he]
      have hT : 0 ≤ ∑ k ∈ Ico (n - d) n, (ν k - μ k) := by
        rw [Finset.sum_sub_distrib]; linarith [htail (n - d) (by omega)]
      have hfm : f (n - (d + 1)) ≤ f (n - d) ∨ ∑ k ∈ Ico (n - d) n, (ν k - μ k) = 0 := by
        by_cases hd0 : d = 0
        · subst hd0; right; simp
        · left; have := hf (n - (d + 1)) (by omega); rwa [he] at this
      rcases hfm with hfm | hfm
      · nlinarith [mul_nonneg (sub_nonneg.2 hfm) hT]
      · rw [hfm] at ih ⊢; nlinarith
  have := key n le_rfl
  simp only [Nat.sub_self, ← Finset.range_eq_Ico] at this
  have h0' : ∑ k ∈ range n, (ν k - μ k) = 0 := by rw [Finset.sum_sub_distrib]; linarith
  rw [h0', mul_zero, sub_zero] at this
  have : ∑ k ∈ range n, (ν k - μ k) * f k = ∑ k ∈ range n, ν k * f k - ∑ k ∈ range n, μ k * f k := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl (fun k _ => by ring)
  linarith

section nat
variable (lam : ℝ) (t : ℕ → ℝ)

lemma Mn_rowsum_le (hl : 0 < lam) (ht : ∀ j, 0 ≤ t j) (ht0 : t 0 = 0) (m j : ℕ) (h : m + 1 ≤ j) :
    ∑ k ∈ range j, Mn lam t m k = 1 := by
  rw [← Finset.sum_range_add_sum_Ico _ h, Mn_rowsum lam t hl ht ht0 m]
  rw [Finset.sum_eq_zero (fun k hk => Mn_gt lam t (by simp at hk; omega))]; ring

/-- lower partial sums of the kernel decrease in m -/
lemma Mn_low_anti (hl : 0 < lam) (ht : ∀ j, 0 ≤ t j) (ht0 : t 0 = 0) (m j : ℕ) :
    ∑ k ∈ range j, Mn lam t (m + 1) k ≤ ∑ k ∈ range j, Mn lam t m k := by
  by_cases hj : j ≤ m + 1
  · rw [Finset.sum_congr rfl (fun k hk => Mn_succ lam t (by simp at hk; omega)), ← Finset.mul_sum]
    have h1 : t (m + 1) / (lam + t (m + 1)) ≤ 1 := by
      rw [div_le_one (by linarith [ht (m + 1)])]; linarith
    have h2 : 0 ≤ ∑ k ∈ range j, Mn lam t m k :=
      Finset.sum_nonneg (fun k _ => Mn_nonneg lam t hl ht m k)
    nlinarith
  · rw [Mn_rowsum_le lam t hl ht ht0 (m + 1) j (by omega), Mn_rowsum_le lam t hl ht ht0 m j (by omega)]

end nat

end BSp

open InterferenceDecision BSp in
theorem solution {K : ℕ} (P : Platform K) (hP : P.Valid) (q q' : Fin (K + 1) → ℝ)
    (hq : ∀ k, 0 ≤ q k ∧ q k ≤ 1) (hq' : ∀ k, 0 ≤ q' k ∧ q' k ≤ 1) (hqq : ∀ k, q k ≤ q' k)
    (hqK : q (Fin.last K) = 0) (hqK' : q' (Fin.last K) = 0)
    (μ ν : Fin (K + 1) → ℝ) (hν : ∀ k, 0 ≤ ν k) (hsum : ∑ k, μ k = ∑ k, ν k)
    (hdom : ∀ k, tailSum μ k ≤ tailSum ν k) (j : Fin (K + 1)) :
    tailSum (fun k' => ∑ m, Platform.bookStep μ q m * P.interKernel m k') j ≤
      tailSum (fun k' => ∑ m, Platform.bookStep ν q' m * P.interKernel m k') j := by
  obtain ⟨_, hl, _, _, ⟨ht0, htp, _⟩⟩ := hP
  set t := extv P.tau with ht_def
  have htnn : ∀ j, 0 ≤ t j := by
    intro j; simp only [ht_def, extv]; split_ifs with h
    · by_cases h0 : (⟨j, h⟩ : Fin (K + 1)) = 0
      · rw [h0, ht0]
      · exact (htp _ h0).le
    · rfl
  have ht0' : t 0 = 0 := by simp [ht_def, extv]; exact ht0
  -- H(m) = P(next ≥ j | post-state m)
  set H : ℕ → ℝ := fun m => 1 - ∑ k ∈ range (j : ℕ), Mn P.lam t m k with hH
  have hHmono : ∀ m, H m ≤ H (m + 1) := by
    intro m; simp only [hH]; linarith [Mn_low_anti P.lam t hl htnn ht0' m j]
  -- tail of a step
  have hstep : ∀ (ρ r : Fin (K + 1) → ℝ), r (Fin.last K) = 0 →
      tailSum (fun k' => ∑ m, Platform.bookStep ρ r m * P.interKernel m k') j =
        ∑ k ∈ range (K + 1), extv ρ k * ((1 - extv r k) * H k + extv r k * H (k + 1)) := by
    intro ρ r hr
    have hrK : extv r K = 0 := by
      have := extv_coe r (Fin.last K); simp only [Fin.val_last] at this; rw [this, hr]
    unfold tailSum
    rw [Finset.sum_comm]
    have h1 : ∀ m : Fin (K + 1), ∑ k' ∈ univ.filter (fun k' => j ≤ k'),
        Platform.bookStep ρ r m * P.interKernel m k' = Platform.bookStep ρ r m * H m := by
      intro m
      rw [← Finset.mul_sum]
      congr 1
      have := tail_eq (fun k' => P.interKernel m k') j
      unfold tailSum at this
      rw [this]
      have hrow : ∑ k ∈ range (K + 1), Mn P.lam t m k = 1 := by
        rw [← Finset.sum_range_add_sum_Ico _ (by omega : (m : ℕ) + 1 ≤ K + 1),
          Mn_rowsum P.lam t hl htnn ht0' m]
        rw [Finset.sum_eq_zero (fun k hk => Mn_gt P.lam t (by simp at hk; omega))]; ring
      have e : ∑ i ∈ Ico (j : ℕ) (K + 1), extv (fun k' => P.interKernel m k') i =
          ∑ i ∈ Ico (j : ℕ) (K + 1), Mn P.lam t m i := by
        apply Finset.sum_congr rfl; intro i hi
        simp only [Finset.mem_Ico] at hi
        have := extv_coe (fun k' => P.interKernel m k') ⟨i, by omega⟩
        simp only at this; rw [this, interKernel_eq]
      rw [e]; simp only [hH]
      rw [← hrow, ← Finset.sum_range_add_sum_Ico _ (by omega : (j : ℕ) ≤ K + 1)]; ring
    rw [Finset.sum_congr rfl (fun m _ => h1 m)]
    have h2 : ∑ m : Fin (K + 1), Platform.bookStep ρ r m * H m = ∑ m ∈ range (K + 1),
        (extv ρ m * (1 - extv r m) + (if m = 0 then 0 else extv ρ (m - 1) * extv r (m - 1))) * H m := by
      rw [← sum_fin_eq (fun m => (extv ρ m * (1 - extv r m) +
        (if m = 0 then 0 else extv ρ (m - 1) * extv r (m - 1))) * H m)]
      exact Finset.sum_congr rfl (fun m _ => by rw [bookStep_eq])
    rw [h2]
    simp only [add_mul, Finset.sum_add_distrib]
    rw [Finset.sum_range_succ' (fun m => (if m = 0 then 0 else extv ρ (m - 1) * extv r (m - 1)) * H m)]
    simp only [Nat.add_sub_cancel, if_true, zero_mul, add_zero, Nat.succ_ne_zero, if_false]
    have e3 : ∑ k ∈ range (K + 1), extv ρ k * ((1 - extv r k) * H k + extv r k * H (k + 1)) =
        ∑ k ∈ range (K + 1), extv ρ k * (1 - extv r k) * H k +
          ∑ k ∈ range (K + 1), extv ρ k * extv r k * H (k + 1) := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl (fun _ _ => by ring)
    rw [e3, Finset.sum_range_succ (fun k => extv ρ k * extv r k * H (k + 1)), hrK]; ring
  rw [hstep μ q hqK, hstep ν q' hqK']
  have hr01 : ∀ (r : Fin (K + 1) → ℝ), (∀ k, 0 ≤ r k ∧ r k ≤ 1) → ∀ k, 0 ≤ extv r k ∧ extv r k ≤ 1 := by
    intro r hr k; unfold extv; split_ifs
    · exact hr _
    · exact ⟨le_rfl, zero_le_one⟩
  have hA : ∑ k ∈ range (K + 1), extv μ k * ((1 - extv q k) * H k + extv q k * H (k + 1)) ≤
      ∑ k ∈ range (K + 1), extv ν k * ((1 - extv q k) * H k + extv q k * H (k + 1)) := by
    apply abel_mono
    · intro i _
      obtain ⟨a0, a1⟩ := hr01 q hq i
      obtain ⟨b0, b1⟩ := hr01 q hq (i + 1)
      have m1 := hHmono i
      have m2 := hHmono (i + 1)
      nlinarith [mul_nonneg (sub_nonneg.2 a1) (sub_nonneg.2 m1), mul_nonneg b0 (sub_nonneg.2 m2)]
    · intro i hi
      rcases Nat.lt_or_ge i (K + 1) with h | h
      · have := hdom ⟨i, h⟩
        rw [tail_eq, tail_eq] at this
        exact this
      · have : i = K + 1 := by omega
        subst this; simp
    · rw [← sum_fin_eq (fun k => extv μ k), ← sum_fin_eq (fun k => extv ν k)]
      simpa only [extv_coe] using hsum
  have hB : ∑ k ∈ range (K + 1), extv ν k * ((1 - extv q k) * H k + extv q k * H (k + 1)) ≤
      ∑ k ∈ range (K + 1), extv ν k * ((1 - extv q' k) * H k + extv q' k * H (k + 1)) := by
    apply Finset.sum_le_sum
    intro k _
    have hνk : 0 ≤ extv ν k := by unfold extv; split_ifs; exact hν _; exact le_rfl
    have hqk : extv q k ≤ extv q' k := by unfold extv; split_ifs; exact hqq _; exact le_rfl
    have m1 := hHmono k
    apply mul_le_mul_of_nonneg_left _ hνk
    nlinarith [mul_nonneg (sub_nonneg.2 hqk) (sub_nonneg.2 m1)]
  linarith
