-- Prove2me | solution 1 for InterferenceDecision.theorem_5_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T07:48:04.24709+00:00
-- url     : https://prove2.me/submissions/bf480d4c-f99b-4f31-b298-efd435710646

import Mathlib
import Definitions.hex_3c.hex_94.Def_InterferenceDecision_Platform
import Theorems.hex_58.hex_42.Thm_InterferenceDecision_bd_ctmcStationary_spec
import Theorems.hex_92.hex_5e.Thm_InterferenceDecision_bd_ctmcStationary_dom
import Theorems.hex_7b.hex_cc.Thm_InterferenceDecision_bd_pasta
import Theorems.hex_e8.hex_b4.Thm_InterferenceDecision_bd_step_mono
import Theorems.hex_9d.hex_61.Thm_InterferenceDecision_bd_path_marginal
import Theorems.hex_c6.hex_43.Thm_InterferenceDecision_theorem_5_2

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

namespace BSp
open InterferenceDecision

variable {K : ℕ}

lemma sum_snoc {A : Type*} [Fintype A] {n : ℕ} (f : (Fin (n + 1) → A) → ℝ) :
    ∑ x, f x = ∑ x' : Fin n → A, ∑ a, f (Fin.snoc x' a) := by
  rw [← (Fin.snocEquiv (fun _ => A)).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  rfl

lemma snoc_lt {A : Type*} {n k : ℕ} (x' : Fin n → A) (a : A) (h : k < n) (h' : k < n + 1) :
    (Fin.snoc x' a : Fin (n + 1) → A) ⟨k, h'⟩ = x' ⟨k, h⟩ := by
  simp [Fin.snoc, h]

lemma snoc_eq {A : Type*} {n : ℕ} (x' : Fin n → A) (a : A) (h' : n < n + 1) :
    (Fin.snoc x' a : Fin (n + 1) → A) ⟨n, h'⟩ = a := by
  simp [Fin.snoc]

lemma sum_bern (r : ℝ) : ∑ b : Bool, bernPmf r b = 1 := by
  simp [Fintype.sum_bool, bernPmf]

lemma sum_bern_zr (r : ℝ) : ∑ b : Bool, bernPmf r b * zr b = r := by
  simp [Fintype.sum_bool, bernPmf, zr]

lemma interKernel_rowsum (P : Platform K) (hP : P.Valid) (m : Fin (K + 1)) :
    ∑ k', P.interKernel m k' = 1 := by
  obtain ⟨_, hl, _, _, ⟨ht0, htp, _⟩⟩ := hP
  have htnn : ∀ j, 0 ≤ extv P.tau j := by
    intro j; simp only [extv]; split_ifs with h
    · by_cases h0 : (⟨j, h⟩ : Fin (K + 1)) = 0
      · rw [h0, ht0]
      · exact (htp _ h0).le
    · rfl
  have ht0' : extv P.tau 0 = 0 := by simp [extv]; exact ht0
  rw [Finset.sum_congr rfl (fun k' _ => interKernel_eq P m k')]
  rw [sum_fin_eq (fun k' => Mn P.lam (extv P.tau) m k')]
  rw [← Finset.sum_range_add_sum_Ico _ (by omega : (m : ℕ) + 1 ≤ K + 1),
    Mn_rowsum P.lam _ hl htnn ht0' m]
  rw [Finset.sum_eq_zero (fun k hk => Mn_gt P.lam _ (by simp at hk; omega))]; ring

/-- booking step as a push-forward -/
lemma bookStep_push (ν q g : Fin (K + 1) → ℝ) (hqK : q (Fin.last K) = 0) :
    ∑ m, Platform.bookStep ν q m * g m =
      ∑ k, ν k * ∑ b : Bool, bernPmf (q k) b * g (Platform.postState k b) := by
  have hrK : extv q K = 0 := by
    have := extv_coe q (Fin.last K); simp only [Fin.val_last] at this; rw [this, hqK]
  have hL : ∑ m, Platform.bookStep ν q m * g m = ∑ m ∈ range (K + 1),
      (extv ν m * (1 - extv q m) + (if m = 0 then 0 else extv ν (m - 1) * extv q (m - 1))) * extv g m := by
    rw [← sum_fin_eq (fun m => (extv ν m * (1 - extv q m) +
      (if m = 0 then 0 else extv ν (m - 1) * extv q (m - 1))) * extv g m)]
    exact Finset.sum_congr rfl (fun m _ => by simp only [bookStep_eq, extv_coe])
  have hR : ∑ k, ν k * ∑ b : Bool, bernPmf (q k) b * g (Platform.postState k b) =
      ∑ k ∈ range (K + 1), extv ν k * ((1 - extv q k) * extv g k + extv q k * extv g (k + 1)) := by
    rw [← sum_fin_eq (fun k => extv ν k * ((1 - extv q k) * extv g k + extv q k * extv g (k + 1)))]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    simp only [Fintype.sum_bool, bernPmf, if_true, Bool.false_eq_true, if_false, extv_coe]
    by_cases hk : (k : ℕ) < K
    · have : Platform.postState k true = ⟨(k : ℕ) + 1, by omega⟩ := by
        simp [Platform.postState]; omega
      rw [this, show Platform.postState k false = k by simp [Platform.postState]]
      rw [show extv g ((k : ℕ) + 1) = g ⟨(k : ℕ) + 1, by omega⟩ from extv_coe g ⟨(k : ℕ) + 1, by omega⟩]
      ring
    · have hkK : k = Fin.last K := by ext; simp; omega
      subst hkK
      rw [hqK, show Platform.postState (Fin.last K) false = Fin.last K by simp [Platform.postState]]
      ring
  rw [hL, hR]
  simp only [add_mul, Finset.sum_add_distrib]
  rw [Finset.sum_range_succ' (fun m => (if m = 0 then 0 else extv ν (m - 1) * extv q (m - 1)) * extv g m)]
  simp only [Nat.add_sub_cancel, if_true, zero_mul, add_zero, Nat.succ_ne_zero, if_false]
  have e3 : ∑ k ∈ range (K + 1), extv ν k * ((1 - extv q k) * extv g k + extv q k * extv g (k + 1)) =
      ∑ k ∈ range (K + 1), extv ν k * (1 - extv q k) * extv g k +
        ∑ k ∈ range (K + 1), extv ν k * extv q k * extv g (k + 1) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl (fun _ _ => by ring)
  rw [e3, Finset.sum_range_succ (fun k => extv ν k * extv q k * extv g (k + 1)), hrK]; ring

/-- the transition into the next customer's state -/
noncomputable def Tn (P : Platform K) (ν₁ : Fin (K + 1) → ℝ) {N : ℕ} (x : Fin N → Fin (K + 1))
    (y : Fin N → Bool) (a : Fin (K + 1)) : ℝ :=
  if h : 0 < N then P.interKernel (Platform.postState (x ⟨N - 1, by omega⟩) (y ⟨N - 1, by omega⟩)) a
  else ν₁ a

lemma Tn_sum (P : Platform K) (hP : P.Valid) (ν₁ : Fin (K + 1) → ℝ) (hν : IsProbVec ν₁) {N : ℕ}
    (x : Fin N → Fin (K + 1)) (y : Fin N → Bool) : ∑ a, Tn P ν₁ x y a = 1 := by
  unfold Tn
  split_ifs
  · exact interKernel_rowsum P hP _
  · exact hν.2

lemma pw_snoc (P : Platform K) (ν₁ : Fin (K + 1) → ℝ) {N : ℕ} (Z : Fin (N + 1) → Bool)
    (x' : Fin N → Fin (K + 1)) (y' : Fin N → Bool) (a : Fin (K + 1)) (b : Bool) :
    P.pathWeight ν₁ Z (Fin.snoc x' a) (Fin.snoc y' b) =
      P.pathWeight ν₁ (Fin.init Z) x' y' * Tn P ν₁ x' y' a *
        bernPmf (P.p (Z (Fin.last N)) a) b := by
  cases N with
  | zero =>
    simp [Platform.pathWeight, Tn, Fin.snoc]
    try ring
  | succ n =>
    unfold Platform.pathWeight Tn
    rw [Fin.prod_univ_castSucc (fun i => bernPmf (P.p (Z i) ((Fin.snoc x' a : Fin (n + 2) → Fin (K + 1)) i))
      ((Fin.snoc y' b : Fin (n + 2) → Bool) i))]
    rw [Fin.prod_univ_castSucc (fun i : Fin (n + 2) => if h : (i : ℕ) + 1 < n + 1 + 1 then
      P.interKernel (Platform.postState ((Fin.snoc x' a : Fin (n + 2) → Fin (K + 1)) i)
        ((Fin.snoc y' b : Fin (n + 2) → Bool) i)) ((Fin.snoc x' a : Fin (n + 2) → Fin (K + 1)) ⟨i + 1, h⟩)
      else 1)]
    rw [Fin.prod_univ_castSucc (fun i : Fin (n + 1) => if h : ((Fin.castSucc i : Fin (n + 2)) : ℕ) + 1 < n + 1 + 1 then
      P.interKernel (Platform.postState ((Fin.snoc x' a : Fin (n + 2) → Fin (K + 1)) (Fin.castSucc i))
        ((Fin.snoc y' b : Fin (n + 2) → Bool) (Fin.castSucc i)))
          ((Fin.snoc x' a : Fin (n + 2) → Fin (K + 1)) ⟨(Fin.castSucc i : Fin (n + 2)) + 1, h⟩)
      else 1)]
    rw [Fin.prod_univ_castSucc (fun i : Fin (n + 1) => if h : (i : ℕ) + 1 < n + 1 then
      P.interKernel (Platform.postState (x' i) (y' i)) (x' ⟨i + 1, h⟩) else 1)]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc, Fin.val_last, Fin.init,
      lt_irrefl, dif_neg (lt_irrefl _), mul_one, dite_false]
    have h0 : (Fin.snoc x' a : Fin (n + 2) → Fin (K + 1)) ⟨0, by omega⟩ = x' ⟨0, by omega⟩ :=
      snoc_lt x' a (by omega) (by omega)
    have hlast : (Fin.snoc x' a : Fin (n + 2) → Fin (K + 1)) ⟨n + 1, by omega⟩ = a := snoc_eq x' a _
    have hmid : ∀ i : Fin n, (if h : (i : ℕ) + 1 < n + 1 + 1 then
        P.interKernel (Platform.postState (x' (Fin.castSucc i)) (y' (Fin.castSucc i)))
          ((Fin.snoc x' a : Fin (n + 2) → Fin (K + 1)) ⟨i + 1, h⟩) else 1) =
        (if h : (i : ℕ) + 1 < n + 1 then
          P.interKernel (Platform.postState (x' (Fin.castSucc i)) (y' (Fin.castSucc i))) (x' ⟨i + 1, h⟩)
          else 1) := by
      intro i
      rw [dif_pos (by omega), dif_pos (by omega), snoc_lt x' a (by omega) (by omega)]
    simp only [dif_pos (show 0 < n + 1 + 1 by omega), dif_pos (show 0 < n + 1 by omega), h0]
    rw [Finset.prod_congr rfl (fun i _ => hmid i)]
    simp only [dif_pos (show n + 1 < n + 1 + 1 by omega), hlast]
    simp only [show n + 1 - 1 = n from rfl]
    ring_nf
    rfl

lemma sum_pw_snoc (P : Platform K) (ν₁ : Fin (K + 1) → ℝ) {N : ℕ} (Z : Fin (N + 1) → Bool)
    (G : (Fin (N + 1) → Fin (K + 1)) → (Fin (N + 1) → Bool) → ℝ) :
    ∑ x, ∑ y, P.pathWeight ν₁ Z x y * G x y =
      ∑ x' : Fin N → Fin (K + 1), ∑ y' : Fin N → Bool, P.pathWeight ν₁ (Fin.init Z) x' y' *
        ∑ a, ∑ b : Bool, Tn P ν₁ x' y' a * bernPmf (P.p (Z (Fin.last N)) a) b *
          G (Fin.snoc x' a) (Fin.snoc y' b) := by
  rw [sum_snoc]
  refine Finset.sum_congr rfl (fun x' _ => ?_)
  rw [Finset.sum_comm, sum_snoc]
  refine Finset.sum_congr rfl (fun y' _ => ?_)
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  rw [pw_snoc]; ring

lemma pw_total (P : Platform K) (hP : P.Valid) (ν₁ : Fin (K + 1) → ℝ) (hν : IsProbVec ν₁) :
    ∀ (N : ℕ) (Z : Fin N → Bool), ∑ x, ∑ y, P.pathWeight ν₁ Z x y = 1 := by
  intro N
  induction N with
  | zero => intro Z; simp [Platform.pathWeight]
  | succ n ih =>
    intro Z
    have := sum_pw_snoc P ν₁ Z (fun _ _ => 1)
    simp only [mul_one] at this
    rw [this]
    rw [← ih (Fin.init Z)]
    refine Finset.sum_congr rfl (fun x' _ => Finset.sum_congr rfl (fun y' _ => ?_))
    rw [show ∑ a, ∑ b : Bool, Tn P ν₁ x' y' a * bernPmf (P.p (Z (Fin.last n)) a) b = 1 by
      rw [← Tn_sum P hP ν₁ hν x' y']
      refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [← Finset.mul_sum, sum_bern, mul_one]]
    ring

lemma lawSeen_congr (P : Platform K) (ν₁ : Fin (K + 1) → ℝ) (ζ ζ' : ℕ → Bool) :
    ∀ i, (∀ j, j < i → ζ j = ζ' j) → P.lawSeen ν₁ ζ i = P.lawSeen ν₁ ζ' i := by
  intro i
  induction i with
  | zero => intro _; rfl
  | succ i ih =>
    intro h
    simp only [Platform.lawSeen]
    rw [ih (fun j hj => h j (by omega)), h i (by omega)]

lemma extendAssign_init {N : ℕ} (Z : Fin (N + 1) → Bool) (j : ℕ) (hj : j < N) :
    extendAssign Z j = extendAssign (Fin.init Z) j := by
  simp [extendAssign, hj, Nat.lt_succ_of_lt hj, Fin.init]

lemma pw_next (P : Platform K) (hP : P.Valid) (ν₁ : Fin (K + 1) → ℝ) :
    ∀ (N : ℕ) (Z : Fin N → Bool) (h : Fin (K + 1) → ℝ),
      ∑ x, ∑ y, P.pathWeight ν₁ Z x y * ∑ a, Tn P ν₁ x y a * h a =
        ∑ k, P.lawSeen ν₁ (extendAssign Z) N k * h k := by
  intro N
  induction N with
  | zero => intro Z h; simp [Platform.pathWeight, Tn, Platform.lawSeen]
  | succ n ih =>
    intro Z h
    have e := sum_pw_snoc P ν₁ Z (fun x y => ∑ a, Tn P ν₁ x y a * h a)
    rw [e]
    have hT : ∀ (x' : Fin n → Fin (K + 1)) (y' : Fin n → Bool) (a' : Fin (K + 1)) (b : Bool),
        ∑ a, Tn P ν₁ (Fin.snoc x' a' : Fin (n + 1) → Fin (K + 1)) (Fin.snoc y' b) a * h a =
          ∑ a, P.interKernel (Platform.postState a' b) a * h a := by
      intro x' y' a' b
      refine Finset.sum_congr rfl (fun a _ => ?_)
      simp only [Tn, dif_pos (Nat.succ_pos n), show n + 1 - 1 = n from rfl,
        snoc_eq x' a', snoc_eq y' b]
    simp only [hT]
    set h' : Fin (K + 1) → ℝ := fun a' => ∑ b : Bool, bernPmf (P.p (Z (Fin.last n)) a') b *
      ∑ a, P.interKernel (Platform.postState a' b) a * h a with hh'
    have e2 : ∀ (x' : Fin n → Fin (K + 1)) (y' : Fin n → Bool),
        ∑ a', ∑ b : Bool, Tn P ν₁ x' y' a' * bernPmf (P.p (Z (Fin.last n)) a') b *
          ∑ a, P.interKernel (Platform.postState a' b) a * h a = ∑ a', Tn P ν₁ x' y' a' * h' a' := by
      intro x' y'
      refine Finset.sum_congr rfl (fun a' _ => ?_)
      simp only [hh', Finset.mul_sum]
      refine Finset.sum_congr rfl (fun b _ => ?_)
      ring
    simp only [e2]
    rw [ih (Fin.init Z) h']
    -- right side
    simp only [Platform.lawSeen, Platform.stepLaw]
    have hz : extendAssign Z n = Z (Fin.last n) := by simp [extendAssign, Fin.last]
    rw [lawSeen_congr P ν₁ (extendAssign Z) (extendAssign (Fin.init Z)) n
      (fun j hj => extendAssign_init Z j hj), hz]
    have hpK : P.p (Z (Fin.last n)) (Fin.last K) = 0 := by
      obtain ⟨_, _, ⟨_, h0, _⟩, ⟨_, h1, _⟩, _⟩ := hP
      unfold Platform.p; split_ifs <;> assumption
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    simp only [mul_assoc, ← Finset.mul_sum]
    rw [bookStep_push _ _ (fun m => ∑ a, P.interKernel m a * h a) hpK]

lemma pw_marginal (P : Platform K) (hP : P.Valid) (ν₁ : Fin (K + 1) → ℝ) (hν : IsProbVec ν₁) :
    ∀ (N : ℕ) (Z : Fin N → Bool) (i : ℕ) (hi : i < N),
      ∑ x, ∑ y, P.pathWeight ν₁ Z x y * zr (y ⟨i, hi⟩) =
        ∑ k, P.lawSeen ν₁ (extendAssign Z) i k * P.p (Z ⟨i, hi⟩) k := by
  intro N
  induction N with
  | zero => intro Z i hi; omega
  | succ n ih =>
    intro Z i hi
    rw [sum_pw_snoc P ν₁ Z (fun x y => zr (y ⟨i, hi⟩))]
    rcases Nat.lt_or_ge i n with hin | hin
    · have hT : ∀ (x' : Fin n → Fin (K + 1)) (y' : Fin n → Bool),
          ∑ a, ∑ b : Bool, Tn P ν₁ x' y' a * bernPmf (P.p (Z (Fin.last n)) a) b *
            zr ((Fin.snoc y' b : Fin (n + 1) → Bool) ⟨i, hi⟩) = zr (y' ⟨i, hin⟩) := by
        intro x' y'
        simp only [snoc_lt y' _ hin hi]
        calc _ = ∑ a, Tn P ν₁ x' y' a * zr (y' ⟨i, hin⟩) :=
              Finset.sum_congr rfl (fun a _ => by rw [← Finset.sum_mul, ← Finset.mul_sum, sum_bern, mul_one])
          _ = zr (y' ⟨i, hin⟩) := by rw [← Finset.sum_mul, Tn_sum P hP ν₁ hν, one_mul]
      simp only [hT]
      rw [ih (Fin.init Z) i hin]
      rw [lawSeen_congr P ν₁ (extendAssign (Fin.init Z)) (extendAssign Z) i
        (fun j hj => (extendAssign_init Z j (by omega)).symm)]
      rfl
    · have hin' : i = n := by omega
      subst hin'
      have hT : ∀ (x' : Fin i → Fin (K + 1)) (y' : Fin i → Bool),
          ∑ a, ∑ b : Bool, Tn P ν₁ x' y' a * bernPmf (P.p (Z (Fin.last i)) a) b *
            zr ((Fin.snoc y' b : Fin (i + 1) → Bool) ⟨i, hi⟩) =
            ∑ a, Tn P ν₁ x' y' a * P.p (Z (Fin.last i)) a := by
        intro x' y'
        refine Finset.sum_congr rfl (fun a _ => ?_)
        simp only [snoc_eq y']
        simp_rw [mul_assoc]
        rw [← Finset.mul_sum, sum_bern_zr]
      simp only [hT]
      rw [pw_next P hP ν₁ i (Fin.init Z)]
      rw [lawSeen_congr P ν₁ (extendAssign (Fin.init Z)) (extendAssign Z) i
        (fun j hj => (extendAssign_init Z j hj).symm)]
      rfl

end BSp


open Finset

namespace BSp
open InterferenceDecision

variable {K : ℕ}

lemma abel_id (n : ℕ) (g f : ℕ → ℝ) :
    ∑ k ∈ range n, g k * f k =
      ∑ i ∈ range n, (f i - (if i = 0 then 0 else f (i - 1))) * ∑ k ∈ Ico i n, g k := by
  induction n with
  | zero => simp
  | succ n ih =>
    have htel : ∀ m, ∑ i ∈ range (m + 1), (f i - (if i = 0 then 0 else f (i - 1))) = f m := by
      intro m
      induction m with
      | zero => simp
      | succ m ihm => rw [Finset.sum_range_succ, ihm]; simp
    have h1 : ∀ i ∈ range (n + 1), (f i - (if i = 0 then 0 else f (i - 1))) * ∑ k ∈ Ico i (n + 1), g k =
        (f i - (if i = 0 then 0 else f (i - 1))) * ∑ k ∈ Ico i n, g k +
          (f i - (if i = 0 then 0 else f (i - 1))) * g n := by
      intro i hi
      rw [Finset.sum_Ico_succ_top (by simp at hi; omega), mul_add]
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, ← Finset.sum_mul, htel,
      Finset.sum_range_succ (fun i => (f i - (if i = 0 then 0 else f (i - 1))) * ∑ k ∈ Ico i n, g k),
      Finset.Ico_self, Finset.sum_empty, mul_zero, add_zero, Finset.sum_range_succ, ih]
    ring

lemma sum_eq_abel (v f : Fin (K + 1) → ℝ) :
    ∑ k, v k * f k = ∑ i ∈ range (K + 1),
      (extv f i - (if i = 0 then 0 else extv f (i - 1))) * ∑ k ∈ Ico i (K + 1), extv v k := by
  rw [← abel_id]
  rw [← sum_fin_eq (fun k => extv v k * extv f k)]
  simp only [extv_coe]

lemma tail0 (v : Fin (K + 1) → ℝ) : ∑ k ∈ Ico 0 (K + 1), extv v k = ∑ k, v k := by
  rw [← Finset.range_eq_Ico, ← sum_fin_eq (fun k => extv v k)]; simp only [extv_coe]

lemma extv_anti (f : Fin (K + 1) → ℝ) (hf : Antitone f) (i : ℕ) (hi : i < K + 1) (h0 : 0 < i) :
    extv f i - extv f (i - 1) ≤ 0 := by
  rw [show extv f i = f ⟨i, hi⟩ from extv_coe f ⟨i, hi⟩,
    show extv f (i - 1) = f ⟨i - 1, by omega⟩ from extv_coe f ⟨i - 1, by omega⟩]
  have := hf (show (⟨i - 1, by omega⟩ : Fin (K + 1)) ≤ ⟨i, hi⟩ from Fin.le_def.2 (by simp))
  linarith

lemma exp_le_of_tail (μ ν f : Fin (K + 1) → ℝ) (hf : Antitone f)
    (htail : ∀ k, tailSum μ k ≤ tailSum ν k) (hsum : ∑ k, μ k = ∑ k, ν k) :
    ∑ k, ν k * f k ≤ ∑ k, μ k * f k := by
  rw [sum_eq_abel, sum_eq_abel]
  apply Finset.sum_le_sum
  intro i hi
  simp only [Finset.mem_range] at hi
  rcases Nat.eq_zero_or_pos i with h | h
  · subst h; rw [tail0, tail0, hsum]
  · rw [if_neg (by omega)]
    have hd := extv_anti f hf i hi h
    have ht := htail ⟨i, hi⟩
    rw [tail_eq, tail_eq] at ht
    exact mul_le_mul_of_nonpos_left ht hd

lemma exp_lt_of_dom (μ ν f : Fin (K + 1) → ℝ) (hf : StrictAnti f)
    (hd : StochDom ν μ) (hsum : ∑ k, μ k = ∑ k, ν k) :
    ∑ k, ν k * f k < ∑ k, μ k * f k := by
  obtain ⟨htail, k0, hk0⟩ := hd
  rw [sum_eq_abel, sum_eq_abel]
  have hk0pos : 0 < (k0 : ℕ) := by
    rcases Nat.eq_zero_or_pos (k0 : ℕ) with h | h
    · exfalso
      have : k0 = 0 := Fin.ext h
      subst this
      rw [tail_eq, tail_eq] at hk0
      simp only [Fin.val_zero] at hk0
      rw [tail0, tail0, hsum] at hk0; exact lt_irrefl _ hk0
    · exact h
  apply Finset.sum_lt_sum
  · intro i hi
    simp only [Finset.mem_range] at hi
    rcases Nat.eq_zero_or_pos i with h | h
    · subst h; rw [tail0, tail0, hsum]
    · rw [if_neg (by omega)]
      have hd := extv_anti f hf.antitone i hi h
      have ht := htail ⟨i, hi⟩
      rw [tail_eq, tail_eq] at ht
      exact mul_le_mul_of_nonpos_left ht hd
  · refine ⟨k0, Finset.mem_range.2 k0.isLt, ?_⟩
    rw [if_neg (by omega)]
    rw [tail_eq, tail_eq] at hk0
    have hd : extv f k0 - extv f ((k0 : ℕ) - 1) < 0 := by
      rw [show extv f k0 = f k0 from extv_coe f k0,
        show extv f ((k0 : ℕ) - 1) = f ⟨(k0 : ℕ) - 1, by omega⟩ from extv_coe f ⟨(k0 : ℕ) - 1, by omega⟩]
      have := hf (show (⟨(k0 : ℕ) - 1, by omega⟩ : Fin (K + 1)) < k0 from Fin.lt_def.2 (by show (k0 : ℕ) - 1 < k0; omega))
      linarith
    exact mul_lt_mul_of_neg_left hk0 hd

/-! ### platform facts -/

lemma p_props (P : Platform K) (hP : P.Valid) (z : Bool) :
    StrictAnti (P.p z) ∧ P.p z (Fin.last K) = 0 ∧ (∀ k, 0 ≤ P.p z k ∧ P.p z k ≤ 1) ∧
      ∀ k : Fin (K + 1), (k : ℕ) < K → 0 < P.p z k := by
  obtain ⟨_, _, h0, h1, _⟩ := hP
  have hb : BookingAssumption (P.p z) := by cases z <;> simpa [Platform.p]
  obtain ⟨ha, hl, hle⟩ := hb
  refine ⟨ha, hl, fun k => ⟨?_, hle k⟩, fun k hk => ?_⟩
  · rw [← hl]; exact ha.antitone (Fin.le_last k)
  · rw [← hl]; exact ha (Fin.lt_def.2 (by simp; omega))

lemma interKernel_nonneg (P : Platform K) (hP : P.Valid) (m k : Fin (K + 1)) :
    0 ≤ P.interKernel m k := by
  obtain ⟨_, hl, _, _, ⟨ht0, htp, _⟩⟩ := hP
  have htnn : ∀ j, 0 ≤ extv P.tau j := by
    intro j; simp only [extv]; split_ifs with h
    · by_cases h0 : (⟨j, h⟩ : Fin (K + 1)) = 0
      · rw [h0, ht0]
      · exact (htp _ h0).le
    · rfl
  rw [interKernel_eq]; exact Mn_nonneg _ _ hl htnn _ _

lemma stepLaw_prob (P : Platform K) (hP : P.Valid) (z : Bool) (ν : Fin (K + 1) → ℝ)
    (hν : IsProbVec ν) : IsProbVec (P.stepLaw z ν) := by
  obtain ⟨_, hpK, hp01, _⟩ := p_props P hP z
  constructor
  · intro k'
    unfold Platform.stepLaw
    apply Finset.sum_nonneg; intro m _
    apply mul_nonneg _ (interKernel_nonneg P hP m k')
    unfold Platform.bookStep
    split_ifs
    · exact mul_nonneg (hν.1 _) (by linarith [(hp01 0).2])
    · exact add_nonneg (mul_nonneg (hν.1 _) (by linarith [(hp01 m).2])) (mul_nonneg (hν.1 _) (hp01 _).1)
  · unfold Platform.stepLaw
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, interKernel_rowsum P hP]
    have := bookStep_push ν (P.p z) (fun _ => 1) hpK
    simp only [mul_one, sum_bern] at this
    simp only [mul_one]
    rw [this, hν.2]

lemma piZ_props (P : Platform K) (hP : P.Valid) (z : Bool) :
    IsProbVec (P.piZ z) ∧ P.stepLaw z (P.piZ z) = P.piZ z := by
  obtain ⟨_, hpK, _, hpos⟩ := p_props P hP z
  have hl := hP.2.1
  have htp := hP.2.2.2.2.2.1
  obtain ⟨hπp, hπs, _⟩ := bd_ctmcStationary_spec (fun k => P.lam * P.p z k) P.tau
    (fun k hk => mul_pos hl (hpos k hk)) htp
  refine ⟨⟨fun k => (hπp k).le, hπs⟩, ?_⟩
  funext k'
  unfold Platform.stepLaw Platform.piZ
  exact bd_pasta P hP (P.p z) hpos hpK k'

lemma sandwich (P : Platform K) (hP : P.Valid) (lo hi ν₁ ql qh : Fin (K + 1) → ℝ)
    (hql : ∀ k, 0 ≤ ql k ∧ ql k ≤ 1) (hqh : ∀ k, 0 ≤ qh k ∧ qh k ≤ 1)
    (hqlK : ql (Fin.last K) = 0) (hqhK : qh (Fin.last K) = 0)
    (hz : ∀ z k, ql k ≤ P.p z k ∧ P.p z k ≤ qh k)
    (hlo : ∀ k', ∑ m, Platform.bookStep lo ql m * P.interKernel m k' = lo k')
    (hhi : ∀ k', ∑ m, Platform.bookStep hi qh m * P.interKernel m k' = hi k')
    (hlop : IsProbVec lo) (hhip : IsProbVec hi) (hν : IsProbVec ν₁)
    (h0l : ∀ k, tailSum lo k ≤ tailSum ν₁ k) (h0h : ∀ k, tailSum ν₁ k ≤ tailSum hi k)
    (ζ : ℕ → Bool) :
    ∀ i, IsProbVec (P.lawSeen ν₁ ζ i) ∧ (∀ k, tailSum lo k ≤ tailSum (P.lawSeen ν₁ ζ i) k) ∧
      (∀ k, tailSum (P.lawSeen ν₁ ζ i) k ≤ tailSum hi k) := by
  intro i
  induction i with
  | zero => exact ⟨hν, h0l, h0h⟩
  | succ i ih =>
    obtain ⟨hp, hl, hh⟩ := ih
    obtain ⟨_, hpK, hp01, _⟩ := p_props P hP (ζ i)
    refine ⟨stepLaw_prob P hP _ _ hp, fun k => ?_, fun k => ?_⟩
    · have := bd_step_mono P hP ql (P.p (ζ i)) hql hp01 (fun k => (hz _ k).1) hqlK hpK lo
        (P.lawSeen ν₁ ζ i) hp.1 (hlop.2.trans hp.2.symm) hl k
      have e : (fun k' => ∑ m, Platform.bookStep lo ql m * P.interKernel m k') = lo := funext hlo
      rw [e] at this
      exact this
    · have := bd_step_mono P hP (P.p (ζ i)) qh hp01 hqh (fun k => (hz _ k).2) hpK hqhK
        (P.lawSeen ν₁ ζ i) hi hhip.1 (hp.2.trans hhip.2.symm) hh k
      have e : (fun k' => ∑ m, Platform.bookStep hi qh m * P.interKernel m k') = hi := funext hhi
      rw [e] at this
      exact this

lemma lawSeen_const (P : Platform K) (ν₁ : Fin (K + 1) → ℝ) (z : Bool)
    (hfix : P.stepLaw z ν₁ = ν₁) (ζ : ℕ → Bool) :
    ∀ i, (∀ j, j < i → ζ j = z) → P.lawSeen ν₁ ζ i = ν₁ := by
  intro i
  induction i with
  | zero => intro _; rfl
  | succ i ih =>
    intro h
    simp only [Platform.lawSeen]
    rw [ih (fun j hj => h j (by omega)), h i (by omega), hfix]

/-- `E[Y_i | Z]` -/
noncomputable def EY (P : Platform K) (ν₁ : Fin (K + 1) → ℝ) {N : ℕ} (Z : Fin N → Bool) (i : Fin N) : ℝ :=
  ∑ k, P.lawSeen ν₁ (extendAssign Z) i k * P.p (Z i) k

lemma condExpGTE_eq (P : Platform K) (hP : P.Valid) (ν₁ : Fin (K + 1) → ℝ) (hν : IsProbVec ν₁)
    {N : ℕ} (Z : Fin N → Bool) :
    P.condExpGTE ν₁ Z = (∑ i, zr (Z i) * EY P ν₁ Z i) / nTreat Z -
      (∑ i, (1 - zr (Z i)) * EY P ν₁ Z i) / nCtrl Z := by
  have hm := (bd_path_marginal P hP ν₁ hν Z).2
  have key : ∀ c : Fin N → ℝ, ∑ x, ∑ y, P.pathWeight ν₁ Z x y * ∑ i, c i * zr (y i) =
      ∑ i, c i * EY P ν₁ Z i := by
    intro c
    simp_rw [Finset.mul_sum]
    calc _ = ∑ x, ∑ i, ∑ y, P.pathWeight ν₁ Z x y * (c i * zr (y i)) :=
          Finset.sum_congr rfl (fun x _ => Finset.sum_comm)
      _ = ∑ i, ∑ x, ∑ y, P.pathWeight ν₁ Z x y * (c i * zr (y i)) := Finset.sum_comm
      _ = _ := by
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [EY, ← hm i, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun x _ => ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun y _ => ?_)
        ring
  unfold Platform.condExpGTE gteHat ybar1 ybar0
  simp_rw [mul_sub, Finset.sum_sub_distrib, mul_div_assoc', ← Finset.sum_div]
  rw [key, key]

lemma sum_zr {N : ℕ} (Z : Fin N → Bool) : ∑ i, zr (Z i) = (nTreat Z : ℝ) := by
  simp [zr, nTreat, Finset.sum_boole]

lemma sum_one_sub_zr {N : ℕ} (Z : Fin N → Bool) : ∑ i, (1 - zr (Z i)) = (nCtrl Z : ℝ) := by
  have : ∀ i, (1 - zr (Z i)) = if Z i = false then 1 else 0 := by
    intro i; cases Z i <;> simp [zr]
  simp only [this]
  simp [nCtrl, Finset.sum_boole]

lemma combine {N : ℕ} (Z : Fin N → Bool) (E : Fin N → ℝ) (r1 r0 s : ℝ)
    (hT : ∀ i, Z i = true → 0 ≤ s * (E i - r1)) (hC : ∀ i, Z i = false → s * (E i - r0) ≤ 0)
    (i0 : Fin N) (hi0 : Z i0 = true) (hs0 : 0 < s * (E i0 - r1))
    (hN1 : 0 < nTreat Z) (hN0 : 0 < nCtrl Z) :
    0 < s * (((∑ i, zr (Z i) * E i) / nTreat Z - (∑ i, (1 - zr (Z i)) * E i) / nCtrl Z) - (r1 - r0)) := by
  set X := ∑ i, zr (Z i) * (s * (E i - r1)) with hX
  set Y := ∑ i, (1 - zr (Z i)) * (s * (E i - r0)) with hY
  have hXp : 0 < X := by
    apply Finset.sum_pos'
    · intro i _
      cases h : Z i
      · simp [zr]
      · simp only [zr, if_true]; linarith [hT i h]
    · exact ⟨i0, Finset.mem_univ _, by rw [hi0]; simp only [zr, if_true]; linarith⟩
  have hYn : Y ≤ 0 := by
    apply Finset.sum_nonpos
    intro i _
    cases h : Z i
    · simp only [zr, Bool.false_eq_true, if_false, sub_zero, one_mul]; exact hC i h
    · simp [zr]
  have eX : X = s * ∑ i, zr (Z i) * E i - s * r1 * nTreat Z := by
    rw [← sum_zr, hX, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  have eY : Y = s * ∑ i, (1 - zr (Z i)) * E i - s * r0 * nCtrl Z := by
    rw [← sum_one_sub_zr, hY, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  have h1 : (0 : ℝ) < nTreat Z := by exact_mod_cast hN1
  have h0 : (0 : ℝ) < nCtrl Z := by exact_mod_cast hN0
  have : s * (((∑ i, zr (Z i) * E i) / nTreat Z - (∑ i, (1 - zr (Z i)) * E i) / nCtrl Z) - (r1 - r0)) =
      X / nTreat Z - Y / nCtrl Z := by
    rw [eX, eY]; field_simp; ring
  rw [this]
  have : 0 < X / nTreat Z := div_pos hXp h1
  have : Y / nCtrl Z ≤ 0 := div_nonpos_of_nonpos_of_nonneg hYn h0.le
  linarith

lemma bernWeight_pos (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1) {N : ℕ} (Z : Fin N → Bool) :
    0 < bernWeight a Z := by
  unfold bernWeight
  apply Finset.prod_pos
  intro i _
  unfold bernPmf; split_ifs <;> linarith

lemma avg_strict (P : Platform K) (hP : P.Valid) (ν₁ : Fin (K + 1) → ℝ) (hν : IsProbVec ν₁)
    (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1) (N : ℕ) (hN : 2 ≤ N) (G s : ℝ)
    (h : ∀ Z : Fin N → Bool, 0 < nCtrl Z → 0 < nTreat Z → 0 < s * (P.condExpGTE ν₁ Z - G)) :
    0 < s * (condExpOf (P.expWeight a ν₁ N)
      (fun ω : Platform.ExpOutcome K N => 0 < nCtrl ω.2.1 ∧ 0 < nTreat ω.2.1) (fun ω => ExpGTE ω) - G) := by
  classical
  have htot := fun Z => (bd_path_marginal P hP ν₁ hν (N := N) Z).1
  set num := ∑ Z : Fin N → Bool, if 0 < nCtrl Z ∧ 0 < nTreat Z then bernWeight a Z * P.condExpGTE ν₁ Z else 0
    with hnum
  set den := ∑ Z : Fin N → Bool, if 0 < nCtrl Z ∧ 0 < nTreat Z then bernWeight a Z else 0 with hden
  have hc : condExpOf (P.expWeight a ν₁ N)
      (fun ω : Platform.ExpOutcome K N => 0 < nCtrl ω.2.1 ∧ 0 < nTreat ω.2.1) (fun ω => ExpGTE ω) =
      num / den := by
    unfold condExpOf probOf
    congr 1
    · simp only [Fintype.sum_prod_type]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun Z _ => ?_)
      by_cases hE : 0 < nCtrl Z ∧ 0 < nTreat Z
      · simp only [hE.1, hE.2, and_self, if_true]
        unfold Platform.condExpGTE
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun x _ => ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun y _ => ?_)
        unfold Platform.expWeight ExpGTE; ring
      · simp [hE]
    · simp only [Fintype.sum_prod_type]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun Z _ => ?_)
      by_cases hE : 0 < nCtrl Z ∧ 0 < nTreat Z
      · simp only [hE.1, hE.2, and_self, if_true]
        rw [← mul_one (bernWeight a Z), ← htot Z, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun x _ => ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun y _ => ?_)
        unfold Platform.expWeight; ring
      · simp [hE]
  -- witness
  let Z0 : Fin N → Bool := fun i => decide ((i : ℕ) = 0)
  have hZ0 : 0 < nCtrl Z0 ∧ 0 < nTreat Z0 := by
    constructor
    · unfold nCtrl; apply Finset.card_pos.2
      exact ⟨⟨1, by omega⟩, by simp [Z0]⟩
    · unfold nTreat; apply Finset.card_pos.2
      exact ⟨⟨0, by omega⟩, by simp [Z0]⟩
  have hdenp : 0 < den := by
    apply Finset.sum_pos'
    · intro Z _; split_ifs
      · exact (bernWeight_pos a ha0 ha1 Z).le
      · exact le_rfl
    · exact ⟨Z0, Finset.mem_univ _, by rw [if_pos hZ0]; exact bernWeight_pos a ha0 ha1 Z0⟩
  have hdiff : 0 < s * (num - G * den) := by
    rw [hnum, hden, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
    apply Finset.sum_pos'
    · intro Z _
      split_ifs with hE
      · have := h Z hE.1 hE.2
        have hb := bernWeight_pos a ha0 ha1 Z
        nlinarith
      · simp
    · refine ⟨Z0, Finset.mem_univ _, ?_⟩
      rw [if_pos hZ0, if_pos hZ0]
      have := h Z0 hZ0.1 hZ0.2
      have hb := bernWeight_pos a ha0 ha1 Z0
      nlinarith
  rw [hc]
  have : num / den - G = (num - G * den) / den := by field_simp
  rw [this, mul_div_assoc']
  exact div_pos hdiff hdenp

lemma perZ (P : Platform K) (hP : P.Valid) (lo hi ql qh : Fin (K + 1) → ℝ) (s : ℝ)
    (hql : ∀ k, 0 ≤ ql k ∧ ql k ≤ 1) (hqh : ∀ k, 0 ≤ qh k ∧ qh k ≤ 1)
    (hqlK : ql (Fin.last K) = 0) (hqhK : qh (Fin.last K) = 0)
    (hz : ∀ z k, ql k ≤ P.p z k ∧ P.p z k ≤ qh k)
    (hlo : ∀ k', ∑ m, Platform.bookStep lo ql m * P.interKernel m k' = lo k')
    (hhi : ∀ k', ∑ m, Platform.bookStep hi qh m * P.interKernel m k' = hi k')
    (hlop : IsProbVec lo) (hhip : IsProbVec hi)
    (h0l : ∀ k, tailSum lo k ≤ tailSum (P.piZ false) k)
    (h0h : ∀ k, tailSum (P.piZ false) k ≤ tailSum hi k)
    (hT : ∀ ν : Fin (K + 1) → ℝ, IsProbVec ν → (∀ k, tailSum lo k ≤ tailSum ν k) →
      (∀ k, tailSum ν k ≤ tailSum hi k) → 0 ≤ s * (∑ k, ν k * P.p true k - P.rho true))
    (hC : ∀ ν : Fin (K + 1) → ℝ, IsProbVec ν → (∀ k, tailSum lo k ≤ tailSum ν k) →
      (∀ k, tailSum ν k ≤ tailSum hi k) → s * (∑ k, ν k * P.p false k - P.rho false) ≤ 0)
    (hS : 0 < s * (∑ k, P.piZ false k * P.p true k - P.rho true))
    {N : ℕ} (Z : Fin N → Bool) (hN0 : 0 < nCtrl Z) (hN1 : 0 < nTreat Z) :
    0 < s * (P.condExpGTE (P.piZ false) Z - P.GTE) := by
  have hπ0 := piZ_props P hP false
  rw [condExpGTE_eq P hP _ hπ0.1 Z, Platform.GTE]
  have hsand := sandwich P hP lo hi (P.piZ false) ql qh hql hqh hqlK hqhK hz hlo hhi hlop hhip hπ0.1
    h0l h0h (extendAssign Z)
  have hSne : (univ.filter (fun i => Z i = true)).Nonempty := by
    rw [← Finset.card_pos]; exact hN1
  set i0 := (univ.filter (fun i => Z i = true)).min' hSne with hi0def
  have hi0 : Z i0 = true := by
    have := Finset.min'_mem _ hSne
    rw [← hi0def] at this
    simpa using this
  apply combine Z (EY P (P.piZ false) Z) (P.rho true) (P.rho false) s
  · intro i hi
    rw [EY, hi]; exact hT _ (hsand i).1 (hsand i).2.1 (hsand i).2.2
  · intro i hi
    rw [EY, hi]; exact hC _ (hsand i).1 (hsand i).2.1 (hsand i).2.2
  · exact hi0
  · rw [EY, hi0]
    have hconst : P.lawSeen (P.piZ false) (extendAssign Z) i0 = P.piZ false := by
      apply lawSeen_const P _ false hπ0.2
      intro j hj
      have hjN : j < N := lt_trans hj i0.isLt
      simp only [extendAssign, dif_pos hjN]
      by_contra hc
      have hjt : Z ⟨j, hjN⟩ = true := by simpa using hc
      have hmem : (⟨j, hjN⟩ : Fin N) ∈ univ.filter (fun i => Z i = true) := by simp [hjt]
      have := Finset.min'_le _ _ hmem
      rw [← hi0def] at this
      have : (i0 : ℕ) ≤ j := this
      omega
    rw [hconst]; exact hS
  · exact hN1
  · exact hN0

end BSp

open InterferenceDecision BSp in
theorem solution {K : ℕ} (P : Platform K) (hP : P.Valid) :
    (P.StrictlyPositive →
      (∀ (N : ℕ) (Z : Fin N → Bool), 0 < nCtrl Z → 0 < nTreat Z →
        P.GTE < P.condExpGTE (P.piZ false) Z ∧ 0 < P.GTE) ∧
      (∀ a : ℝ, 0 < a → a < 1 → ∀ N : ℕ, 2 ≤ N →
        P.GTE < condExpOf (P.expWeight a (P.piZ false) N) (fun ω : Platform.ExpOutcome K N => 0 < nCtrl ω.2.1 ∧ 0 < nTreat ω.2.1) (fun ω => ExpGTE ω) ∧
          0 < P.GTE)) ∧
    (P.StrictlyNegative →
      (∀ (N : ℕ) (Z : Fin N → Bool), 0 < nCtrl Z → 0 < nTreat Z →
        P.condExpGTE (P.piZ false) Z < P.GTE ∧ P.GTE < 0) ∧
      (∀ a : ℝ, 0 < a → a < 1 → ∀ N : ℕ, 2 ≤ N →
        condExpOf (P.expWeight a (P.piZ false) N) (fun ω : Platform.ExpOutcome K N => 0 < nCtrl ω.2.1 ∧ 0 < nTreat ω.2.1) (fun ω => ExpGTE ω) < P.GTE ∧
          P.GTE < 0)) ∧
    (P.StrictlySignConsistent →
      ∀ a : ℝ, 0 < a → a < 1 → ∀ N : ℕ, 2 ≤ N →
        |P.GTE| < |condExpOf (P.expWeight a (P.piZ false) N) (fun ω : Platform.ExpOutcome K N => 0 < nCtrl ω.2.1 ∧ 0 < nTreat ω.2.1) (fun ω => ExpGTE ω)|) := by
  have hp0 := p_props P hP false
  have hp1 := p_props P hP true
  have hπ0 := piZ_props P hP false
  have hπ1 := piZ_props P hP true
  have hl := hP.2.1
  have htp := hP.2.2.2.2.2.1
  have h52 := theorem_5_2 P hP 0 le_rfl zero_le_one
  have hfix : ∀ z : Bool, ∀ k', ∑ m, Platform.bookStep (P.piZ z) (P.p z) m * P.interKernel m k' =
      P.piZ z k' := by
    intro z k'
    have := congrFun (piZ_props P hP z).2 k'
    unfold Platform.stepLaw at this
    exact this
  have hpf : P.p false = P.p0 := by simp [Platform.p]
  have hpt : P.p true = P.p1 := by simp [Platform.p]
  have hkK : ∀ k : Fin (K + 1), P.p false k ≠ P.p true k → (k : ℕ) < K := by
    intro k hk
    by_contra hc
    have : k = Fin.last K := by ext; simp; omega
    subst this
    exact hk (by rw [hp0.2.1, hp1.2.1])
  have hsum01 : ∑ k, P.piZ false k = ∑ k, P.piZ true k := by rw [hπ0.1.2, hπ1.1.2]
  have pos_part : P.StrictlyPositive → ∀ (N : ℕ) (Z : Fin N → Bool), 0 < nCtrl Z → 0 < nTreat Z →
      P.GTE < P.condExpGTE (P.piZ false) Z := by
    intro hpos
    obtain ⟨hle, k, hk⟩ := hpos
    have dom := bd_ctmcStationary_dom (fun k => P.lam * P.p false k) (fun k => P.lam * P.p true k) P.tau
      (fun k hk => mul_pos hl (hp0.2.2.2 k hk))
      (fun k _ => by rw [hpf, hpt]; exact mul_le_mul_of_nonneg_left (hle k) hl.le) htp
    have hstrict : StochDom (P.piZ true) (P.piZ false) :=
      dom.2 ⟨k, hkK k (by rw [hpf, hpt]; exact hk.ne), by
        show P.lam * P.p false k < P.lam * P.p true k
        rw [hpf, hpt]; exact mul_lt_mul_of_pos_left hk hl⟩
    intro N Z h0 h1
    have := perZ P hP (P.piZ false) (P.piZ true) (P.p false) (P.p true) 1 hp0.2.2.1 hp1.2.2.1
      hp0.2.1 hp1.2.1
      (fun z k => by cases z <;> simp only [hpf, hpt, Platform.p, Bool.false_eq_true, if_false, if_true,
        le_refl, true_and, and_true] <;> exact hle k)
      (hfix false) (hfix true) hπ0.1 hπ1.1 (fun k => le_refl _) dom.1
      (fun ν hν _ hh => by
        have := exp_le_of_tail ν (P.piZ true) (P.p true) hp1.1.antitone hh (hν.2.trans hπ1.1.2.symm)
        unfold Platform.rho; linarith)
      (fun ν hν hl' _ => by
        have := exp_le_of_tail (P.piZ false) ν (P.p false) hp0.1.antitone hl' (hπ0.1.2.trans hν.2.symm)
        unfold Platform.rho; linarith)
      (by
        have := exp_lt_of_dom (P.piZ false) (P.piZ true) (P.p true) hp1.1 hstrict hsum01
        unfold Platform.rho; linarith)
      Z h0 h1
    linarith
  have neg_part : P.StrictlyNegative → ∀ (N : ℕ) (Z : Fin N → Bool), 0 < nCtrl Z → 0 < nTreat Z →
      P.condExpGTE (P.piZ false) Z < P.GTE := by
    intro hneg
    obtain ⟨hle, k, hk⟩ := hneg
    have dom := bd_ctmcStationary_dom (fun k => P.lam * P.p true k) (fun k => P.lam * P.p false k) P.tau
      (fun k hk => mul_pos hl (hp1.2.2.2 k hk))
      (fun k _ => by rw [hpf, hpt]; exact mul_le_mul_of_nonneg_left (hle k) hl.le) htp
    have hstrict : StochDom (P.piZ false) (P.piZ true) :=
      dom.2 ⟨k, hkK k (by rw [hpf, hpt]; exact hk.ne'), by
        show P.lam * P.p true k < P.lam * P.p false k
        rw [hpf, hpt]; exact mul_lt_mul_of_pos_left hk hl⟩
    intro N Z h0 h1
    have := perZ P hP (P.piZ true) (P.piZ false) (P.p true) (P.p false) (-1) hp1.2.2.1 hp0.2.2.1
      hp1.2.1 hp0.2.1
      (fun z k => by cases z <;> simp only [hpf, hpt, Platform.p, Bool.false_eq_true, if_false, if_true,
        le_refl, true_and, and_true] <;> exact hle k)
      (hfix true) (hfix false) hπ1.1 hπ0.1 dom.1 (fun k => le_refl _)
      (fun ν hν hl' _ => by
        have := exp_le_of_tail (P.piZ true) ν (P.p true) hp1.1.antitone hl' (hπ1.1.2.trans hν.2.symm)
        unfold Platform.rho; linarith)
      (fun ν hν _ hh => by
        have := exp_le_of_tail ν (P.piZ false) (P.p false) hp0.1.antitone hh (hν.2.trans hπ0.1.2.symm)
        unfold Platform.rho; linarith)
      (by
        have := exp_lt_of_dom (P.piZ true) (P.piZ false) (P.p true) hp1.1 hstrict hsum01.symm
        unfold Platform.rho; linarith)
      Z h0 h1
    linarith
  have avg_pos : P.StrictlyPositive → ∀ a : ℝ, 0 < a → a < 1 → ∀ N : ℕ, 2 ≤ N →
      P.GTE < condExpOf (P.expWeight a (P.piZ false) N)
        (fun ω : Platform.ExpOutcome K N => 0 < nCtrl ω.2.1 ∧ 0 < nTreat ω.2.1) (fun ω => ExpGTE ω) := by
    intro hpos a ha0 ha1 N hN
    have := avg_strict P hP (P.piZ false) hπ0.1 a ha0 ha1 N hN P.GTE 1
      (fun Z h0 h1 => by have := pos_part hpos N Z h0 h1; linarith)
    linarith
  have avg_neg : P.StrictlyNegative → ∀ a : ℝ, 0 < a → a < 1 → ∀ N : ℕ, 2 ≤ N →
      condExpOf (P.expWeight a (P.piZ false) N)
        (fun ω : Platform.ExpOutcome K N => 0 < nCtrl ω.2.1 ∧ 0 < nTreat ω.2.1) (fun ω => ExpGTE ω) < P.GTE := by
    intro hneg a ha0 ha1 N hN
    have := avg_strict P hP (P.piZ false) hπ0.1 a ha0 ha1 N hN P.GTE (-1)
      (fun Z h0 h1 => by have := neg_part hneg N Z h0 h1; linarith)
    linarith
  refine ⟨fun hpos => ⟨fun N Z h0 h1 => ⟨pos_part hpos N Z h0 h1, (h52.1 hpos).2⟩,
      fun a ha0 ha1 N hN => ⟨avg_pos hpos a ha0 ha1 N hN, (h52.1 hpos).2⟩⟩,
    fun hneg => ⟨fun N Z h0 h1 => ⟨neg_part hneg N Z h0 h1, (h52.2.1 hneg).2⟩,
      fun a ha0 ha1 N hN => ⟨avg_neg hneg a ha0 ha1 N hN, (h52.2.1 hneg).2⟩⟩, ?_⟩
  intro hsc a ha0 ha1 N hN
  rcases hsc with hpos | hneg
  · have h1 := avg_pos hpos a ha0 ha1 N hN
    have h2 := (h52.1 hpos).2
    rw [abs_of_pos h2, abs_of_pos (by linarith)]; exact h1
  · have h1 := avg_neg hneg a ha0 ha1 N hN
    have h2 := (h52.2.1 hneg).2
    rw [abs_of_neg h2, abs_of_neg (by linarith)]; linarith
