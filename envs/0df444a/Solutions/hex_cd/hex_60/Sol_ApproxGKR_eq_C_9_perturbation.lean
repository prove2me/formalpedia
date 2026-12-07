-- Prove2me | solution 1 for ApproxGKR.eq_C_9_perturbation
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-06T18:07:38.858434+00:00
-- url     : https://prove2.me/submissions/144304b7-2fb4-4857-869a-709b241ed774

import Mathlib
import Definitions.hex_b2.hex_4d.Def_ApproxGKR_mvNorm1
import Definitions.hex_a0.hex_4f.Def_ApproxGKR_lagrangeBasis
import Definitions.hex_20.hex_96.Def_ApproxGKR_AbsAccepts

open ApproxGKR

lemma approxGKR_n1_eq_of_subset {σ : Type*} (p : MvPolynomial σ ℂ) (S : Finset (σ →₀ ℕ))
    (hS : p.support ⊆ S) : mvNorm1 p = ∑ s ∈ S, ‖p.coeff s‖ := by
  unfold mvNorm1
  refine Finset.sum_subset hS fun s _ hs => ?_
  rw [MvPolynomial.notMem_support_iff.mp hs, norm_zero]

lemma approxGKR_n1_nonneg {σ : Type*} (p : MvPolynomial σ ℂ) : 0 ≤ mvNorm1 p :=
  Finset.sum_nonneg fun _ _ => norm_nonneg _

lemma approxGKR_n1_add_le {σ : Type*} (p q : MvPolynomial σ ℂ) :
    mvNorm1 (p + q) ≤ mvNorm1 p + mvNorm1 q := by
  classical
  rw [approxGKR_n1_eq_of_subset (p + q) (p.support ∪ q.support) MvPolynomial.support_add,
    approxGKR_n1_eq_of_subset p (p.support ∪ q.support) Finset.subset_union_left,
    approxGKR_n1_eq_of_subset q (p.support ∪ q.support) Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun s _ => by rw [MvPolynomial.coeff_add]; exact norm_add_le _ _

lemma approxGKR_n1_zero {σ : Type*} : mvNorm1 (0 : MvPolynomial σ ℂ) = 0 := by
  simp [mvNorm1]

lemma approxGKR_n1_sum_le {σ ι : Type*} (S : Finset ι) (f : ι → MvPolynomial σ ℂ) :
    mvNorm1 (∑ i ∈ S, f i) ≤ ∑ i ∈ S, mvNorm1 (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [approxGKR_n1_zero]
  | insert i S hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (approxGKR_n1_add_le _ _).trans (by gcongr)

lemma approxGKR_n1_monomial_le {σ : Type*} (s : σ →₀ ℕ) (c : ℂ) :
    mvNorm1 (MvPolynomial.monomial s c) ≤ ‖c‖ := by
  classical
  rw [approxGKR_n1_eq_of_subset _ {s} MvPolynomial.support_monomial_subset]
  simp

lemma approxGKR_n1_mul_le {σ : Type*} (p q : MvPolynomial σ ℂ) :
    mvNorm1 (p * q) ≤ mvNorm1 p * mvNorm1 q := by
  classical
  conv_lhs => rw [p.as_sum, q.as_sum, Finset.sum_mul_sum]
  refine (approxGKR_n1_sum_le _ _).trans ?_
  unfold mvNorm1
  rw [Finset.sum_mul_sum]
  refine Finset.sum_le_sum fun a _ => (approxGKR_n1_sum_le _ _).trans ?_
  refine Finset.sum_le_sum fun b _ => ?_
  rw [MvPolynomial.monomial_mul, ← norm_mul]
  exact approxGKR_n1_monomial_le _ _

lemma approxGKR_n1_C_le {σ : Type*} (c : ℂ) : mvNorm1 (MvPolynomial.C c : MvPolynomial σ ℂ) ≤ ‖c‖ :=
  approxGKR_n1_monomial_le 0 c

lemma approxGKR_n1_C_mul_le {σ : Type*} (c : ℂ) (p : MvPolynomial σ ℂ) :
    mvNorm1 (MvPolynomial.C c * p) ≤ ‖c‖ * mvNorm1 p :=
  (approxGKR_n1_mul_le _ _).trans
    (mul_le_mul_of_nonneg_right (approxGKR_n1_C_le c) (approxGKR_n1_nonneg p))

lemma approxGKR_n1_X_pow_le {σ : Type*} (j : σ) (n : ℕ) :
    mvNorm1 ((MvPolynomial.X j : MvPolynomial σ ℂ) ^ n) ≤ 1 := by
  rw [MvPolynomial.X_pow_eq_monomial]
  exact (approxGKR_n1_monomial_le _ _).trans (by simp)

lemma approxGKR_n1_prod_le {σ ι : Type*} (S : Finset ι) (f : ι → MvPolynomial σ ℂ)
    (hf : ∀ i ∈ S, mvNorm1 (f i) ≤ 1) : mvNorm1 (∏ i ∈ S, f i) ≤ 1 := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using approxGKR_n1_C_le (σ := σ) 1
  | insert i S hi ih =>
    rw [Finset.prod_insert hi]
    refine (approxGKR_n1_mul_le _ _).trans ?_
    have h1 := hf i (Finset.mem_insert_self _ _)
    have h2 := ih fun k hk => hf k (Finset.mem_insert_of_mem hk)
    nlinarith [approxGKR_n1_nonneg (f i), approxGKR_n1_nonneg (∏ k ∈ S, f k)]

lemma approxGKR_eval_le {m : ℕ} (P : MvPolynomial (Fin m) ℂ) (z : Fin m → ℂ)
    (hz : ∀ j, ‖z j‖ ≤ 1) : ‖MvPolynomial.eval z P‖ ≤ mvNorm1 P := by
  rw [MvPolynomial.eval_eq]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun s _ => ?_)
  rw [norm_mul, norm_prod]
  refine mul_le_of_le_one_right (norm_nonneg _) (Finset.prod_le_one (fun _ _ => norm_nonneg _)
    fun j _ => ?_)
  rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hz j)

/-! Roots of unity. -/

lemma approxGKR_root_eq_pow (h a : ℕ) :
    root h a = Complex.exp (2 * Real.pi * Complex.I / h) ^ a := by
  rw [root, ← Complex.exp_nat_mul]; congr 1; ring

lemma approxGKR_isPrimitiveRoot (h : ℕ) (hh : 1 ≤ h) :
    IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / h)) h :=
  Complex.isPrimitiveRoot_exp h (by omega)

lemma approxGKR_prim_sum {μ : ℂ} {h : ℕ} (hμ : IsPrimitiveRoot μ h) (k : ℕ) :
    ∑ a : Fin h, (μ ^ a.val) ^ k = if h ∣ k then (h : ℂ) else 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun a => (μ ^ a) ^ k)]
  simp_rw [← pow_mul, mul_comm _ k, pow_mul]
  split_ifs with hk
  · rw [(hμ.pow_eq_one_iff_dvd k).mpr hk]; simp
  · have h1 : μ ^ k ≠ 1 := fun he => hk ((hμ.pow_eq_one_iff_dvd k).mp he)
    rw [geom_sum_eq h1, ← pow_mul, mul_comm, pow_mul, hμ.pow_eq_one, one_pow, sub_self, zero_div]

lemma approxGKR_root_sum (h : ℕ) (hh : 1 ≤ h) (k : ℕ) :
    ∑ a : Fin h, root h a.val ^ k = if h ∣ k then (h : ℂ) else 0 := by
  simp_rw [approxGKR_root_eq_pow]
  exact approxGKR_prim_sum (approxGKR_isPrimitiveRoot h hh) k

lemma approxGKR_root_inv_sum (h : ℕ) (hh : 1 ≤ h) (k : ℕ) :
    ∑ a : Fin h, (root h a.val)⁻¹ ^ k = if h ∣ k then (h : ℂ) else 0 := by
  simp_rw [approxGKR_root_eq_pow, ← inv_pow]
  exact approxGKR_prim_sum (approxGKR_isPrimitiveRoot h hh).inv k

lemma approxGKR_norm_root_inv (h a : ℕ) (hh : 1 ≤ h) : ‖(root h a)⁻¹‖ = 1 := by
  rw [approxGKR_root_eq_pow, norm_inv, norm_pow,
    (approxGKR_isPrimitiveRoot h hh).norm'_eq_one (by omega), one_pow, inv_one]

/-! Lagrange basis. -/

lemma approxGKR_lagrange_eval_eq (h : ℕ) (a : Fin h) (x : ℂ) :
    (lagrangeBasis h a).eval x =
      (h : ℂ)⁻¹ * ∑ t ∈ Finset.range h, (root h a.val)⁻¹ ^ t * x ^ t := by
  simp only [lagrangeBasis, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_finsetSum,
    Polynomial.eval_pow, Polynomial.eval_X, mul_pow]

lemma approxGKR_lagrange_eval (h : ℕ) (hh : 1 ≤ h) (a a' : Fin h) :
    (lagrangeBasis h a).eval (root h a'.val) = if a = a' then 1 else 0 := by
  have hh0 : (h : ℂ) ≠ 0 := by exact_mod_cast (show h ≠ 0 by omega)
  have hne : ∀ b : ℕ, root h b ≠ 0 := fun b => Complex.exp_ne_zero _
  have hinj : ∀ b b' : Fin h, root h b.val = root h b'.val → b = b' := by
    intro b b' he
    rw [approxGKR_root_eq_pow, approxGKR_root_eq_pow] at he
    exact Fin.ext ((approxGKR_isPrimitiveRoot h hh).pow_inj b.isLt b'.isLt he)
  have hpow : ∀ b : ℕ, root h b ^ h = 1 := fun b => by
    rw [approxGKR_root_eq_pow, pow_right_comm, (approxGKR_isPrimitiveRoot h hh).pow_eq_one,
      one_pow]
  simp only [lagrangeBasis, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_finsetSum,
    Polynomial.eval_pow, Polynomial.eval_X]
  set w := (root h a.val)⁻¹ * root h a'.val
  split_ifs with hae
  · subst hae
    have : w = 1 := inv_mul_cancel₀ (hne _)
    rw [this]; simp [hh0]
  · have hw1 : w ≠ 1 := by
      intro hw
      apply hae
      apply hinj
      have := congrArg (fun x => root h a.val * x) hw
      simp only [w, ← mul_assoc, mul_inv_cancel₀ (hne _), one_mul, mul_one] at this
      exact this.symm
    have hwh : w ^ h = 1 := by simp only [w, mul_pow, inv_pow, hpow, inv_one, one_mul]
    rw [geom_sum_eq hw1, hwh, sub_self, zero_div, mul_zero]

lemma approxGKR_eval_aeval_X {m : ℕ} (x : Fin m → ℂ) (j : Fin m) (p : Polynomial ℂ) :
    MvPolynomial.eval x (Polynomial.aeval (MvPolynomial.X j) p) = p.eval (x j) := by
  have := Polynomial.aeval_algHom_apply (MvPolynomial.aeval x) (MvPolynomial.X j) p
  rw [MvPolynomial.aeval_X] at this
  rw [← MvPolynomial.coe_aeval_eq_eval]
  exact this.symm.trans (by rw [Polynomial.aeval_def, Polynomial.eval, Algebra.algebraMap_self])

lemma approxGKR_inner (h s : ℕ) (hs : s ∈ Finset.Ico 1 h) (f : ℕ → ℂ) :
    ∑ t ∈ Finset.range h, (if h ∣ s + t then f t else 0) = f (h - s) := by
  obtain ⟨hs1, hs2⟩ := Finset.mem_Ico.mp hs
  rw [Finset.sum_eq_single (h - s)]
  · rw [if_pos (by rw [Nat.add_sub_cancel' hs2.le])]
  · intro t ht hne
    rw [if_neg]
    intro hd
    have ht' := Finset.mem_range.mp ht
    have := Nat.eq_of_dvd_of_lt_two_mul (by omega) hd (by omega)
    omega
  · intro hn; exact absurd (Finset.mem_range.mpr (by omega)) hn

lemma approxGKR_eqH (h : ℕ) (hh : 1 ≤ h) (ρ z : ℂ) :
    eqH h ρ z = (h : ℂ)⁻¹ * (1 + ∑ t ∈ Finset.Ico 1 h, ρ ^ t * z ^ (h - t)) := by
  have hh0 : (h : ℂ) ≠ 0 := by exact_mod_cast (show h ≠ 0 by omega)
  have step : eqH h ρ z = (h : ℂ)⁻¹ * (h : ℂ)⁻¹ * ∑ s ∈ Finset.range h, ∑ t ∈ Finset.range h,
      ρ ^ s * z ^ t * ∑ a : Fin h, (root h a.val)⁻¹ ^ (s + t) := by
    have e1 : eqH h ρ z = ∑ a : Fin h, ∑ s ∈ Finset.range h, ∑ t ∈ Finset.range h,
        (h : ℂ)⁻¹ * (h : ℂ)⁻¹ * (ρ ^ s * z ^ t * (root h a.val)⁻¹ ^ (s + t)) := by
      simp only [eqH, approxGKR_lagrange_eval_eq]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [mul_mul_mul_comm, Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun t _ => by ring
    rw [e1, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
  rw [step]
  simp only [approxGKR_root_inv_sum h hh, mul_ite, mul_zero]
  have hsplit : ∀ g : ℕ → ℂ, ∑ s ∈ Finset.range h, g s = g 0 + ∑ s ∈ Finset.Ico 1 h, g s := by
    intro g
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega)]
  rw [hsplit]
  have h0 : ∑ t ∈ Finset.range h, (if h ∣ 0 + t then ρ ^ 0 * z ^ t * (h : ℂ) else 0) = h := by
    rw [Finset.sum_eq_single 0]
    · simp
    · intro t ht hne
      rw [if_neg]
      intro hd
      exact hne (Nat.eq_zero_of_dvd_of_lt (by simpa using hd) (Finset.mem_range.mp ht))
    · intro hn; exact absurd (Finset.mem_range.mpr (by omega)) hn
  rw [h0, Finset.sum_congr rfl fun s hs => approxGKR_inner h s hs (fun t => ρ ^ s * z ^ t * h),
    ← Finset.sum_mul]
  field_simp


lemma approxGKR_eqMv_label (h : ℕ) (hh : 1 ≤ h) (m : ℕ) (ρ : Fin m → ℂ) (g : Fin m → Fin h) :
    MvPolynomial.eval (labelPoint g) (eqMv h ρ) = MvPolynomial.eval ρ (chi g) := by
  simp only [eqMv, chi, map_prod, map_sum, map_mul, MvPolynomial.eval_C, approxGKR_eval_aeval_X,
    labelPoint, approxGKR_lagrange_eval h hh, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]

lemma approxGKR_lagrange_coeff (h : ℕ) (a : Fin h) (n : ℕ) :
    (lagrangeBasis h a).coeff n =
      if n < h then (h : ℂ)⁻¹ * (root h a.val)⁻¹ ^ n else 0 := by
  simp only [lagrangeBasis, Polynomial.coeff_C_mul, Polynomial.finsetSum_coeff, mul_pow,
    ← Polynomial.C_pow, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_range]

lemma approxGKR_polyNorm1_lagrange (h : ℕ) (hh : 1 ≤ h) (a : Fin h) :
    polyNorm1 (lagrangeBasis h a) = 1 := by
  have hh0 : (h : ℝ) ≠ 0 := by exact_mod_cast (show h ≠ 0 by omega)
  unfold polyNorm1
  rw [Finset.sum_subset (s₂ := Finset.range h)]
  · rw [Finset.sum_congr rfl fun n hn => by
      rw [approxGKR_lagrange_coeff, if_pos (Finset.mem_range.mp hn), norm_mul, norm_pow,
        approxGKR_norm_root_inv h _ hh, one_pow, mul_one, norm_inv, Complex.norm_natCast]]
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp
  · intro n hn
    rw [Polynomial.mem_support_iff, approxGKR_lagrange_coeff] at hn
    by_contra hc
    exact hn (if_neg (fun h' => hc (Finset.mem_range.mpr h')))
  · intro n _ hn
    rw [Polynomial.notMem_support_iff.mp hn, norm_zero]

lemma approxGKR_n1_aeval_lagrange (h : ℕ) (hh : 1 ≤ h) {m : ℕ} (j : Fin m) (a : Fin h) :
    mvNorm1 (Polynomial.aeval (MvPolynomial.X j : MvPolynomial (Fin m) ℂ) (lagrangeBasis h a)) ≤ 1 := by
  have hh0 : (h : ℝ) ≠ 0 := by exact_mod_cast (show h ≠ 0 by omega)
  simp only [lagrangeBasis, map_mul, map_sum, mul_pow, ← Polynomial.C_pow, Polynomial.aeval_C,
    Polynomial.aeval_X_pow, MvPolynomial.algebraMap_eq]
  refine (approxGKR_n1_C_mul_le _ _).trans ?_
  have hs : mvNorm1 (∑ t ∈ Finset.range h,
      MvPolynomial.C ((root h a.val)⁻¹ ^ t) * (MvPolynomial.X j : MvPolynomial (Fin m) ℂ) ^ t)
      ≤ h := by
    refine (approxGKR_n1_sum_le _ _).trans ?_
    calc _ ≤ ∑ t ∈ Finset.range h, (1 : ℝ) := Finset.sum_le_sum fun t _ => by
          refine (approxGKR_n1_C_mul_le _ _).trans ?_
          rw [norm_pow, approxGKR_norm_root_inv h _ hh, one_pow, one_mul]
          exact approxGKR_n1_X_pow_le _ _
      _ = h := by simp
  rw [norm_inv, Complex.norm_natCast]
  calc (h : ℝ)⁻¹ * _ ≤ (h : ℝ)⁻¹ * h := by gcongr
    _ = 1 := inv_mul_cancel₀ hh0

lemma approxGKR_n1_chi (h : ℕ) (hh : 1 ≤ h) {m : ℕ} (g : Fin m → Fin h) : mvNorm1 (chi g) ≤ 1 :=
  approxGKR_n1_prod_le _ _ fun j _ => approxGKR_n1_aeval_lagrange h hh j (g j)

lemma approxGKR_n1_extension (h : ℕ) (hh : 1 ≤ h) (m : ℕ) (f : (Fin m → Fin h) → ℂ) (B : ℝ)
    (hB : ∀ g, ‖f g‖ ≤ B) : mvNorm1 (extension f) ≤ (h : ℝ) ^ m * B := by
  unfold extension
  refine (approxGKR_n1_sum_le _ _).trans ?_
  calc _ ≤ ∑ g : Fin m → Fin h, B := Finset.sum_le_sum fun g _ => by
        refine (approxGKR_n1_C_mul_le _ _).trans ?_
        calc ‖f g‖ * mvNorm1 (chi g) ≤ ‖f g‖ * 1 :=
              mul_le_mul_of_nonneg_left (approxGKR_n1_chi h hh g) (norm_nonneg _)
          _ ≤ B := by rw [mul_one]; exact hB g
    _ = (h : ℝ) ^ m * B := by simp [Finset.sum_const, Fintype.card_fin]

/-- The polynomial `z ↦ eq_H(ρ, z)`. -/
lemma approxGKR_eqH_poly (h : ℕ) (hh : 1 ≤ h) (ρ : ℂ) :
    ∑ a : Fin h, Polynomial.C ((lagrangeBasis h a).eval ρ) * lagrangeBasis h a =
      Polynomial.C ((h : ℂ)⁻¹) *
        (1 + ∑ t ∈ Finset.Ico 1 h, Polynomial.C (ρ ^ t) * Polynomial.X ^ (h - t)) := by
  refine Polynomial.funext fun z => ?_
  have := approxGKR_eqH h hh ρ z
  simp only [eqH] at this
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, this,
    Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_pow, Polynomial.eval_X]

lemma approxGKR_n1_eqMv (h : ℕ) (hh : 1 ≤ h) {m : ℕ} (ρ : Fin m → ℂ) (hρ : ∀ j, ‖ρ j‖ ≤ 1) :
    mvNorm1 (eqMv h ρ) ≤ 1 := by
  have hh0 : (h : ℝ) ≠ 0 := by exact_mod_cast (show h ≠ 0 by omega)
  refine approxGKR_n1_prod_le _ _ fun j _ => ?_
  have e : ∑ a : Fin h, MvPolynomial.C ((lagrangeBasis h a).eval (ρ j)) *
      Polynomial.aeval (MvPolynomial.X j : MvPolynomial (Fin m) ℂ) (lagrangeBasis h a) =
      Polynomial.aeval (MvPolynomial.X j : MvPolynomial (Fin m) ℂ)
        (∑ a : Fin h, Polynomial.C ((lagrangeBasis h a).eval (ρ j)) * lagrangeBasis h a) := by
    simp only [map_sum, map_mul, Polynomial.aeval_C, MvPolynomial.algebraMap_eq]
  rw [e, approxGKR_eqH_poly h hh]
  simp only [map_mul, map_add, map_one, map_sum, Polynomial.aeval_C, Polynomial.aeval_X_pow,
    MvPolynomial.algebraMap_eq]
  refine (approxGKR_n1_C_mul_le _ _).trans ?_
  have hs : mvNorm1 (1 + ∑ t ∈ Finset.Ico 1 h,
      MvPolynomial.C (ρ j ^ t) * (MvPolynomial.X j : MvPolynomial (Fin m) ℂ) ^ (h - t)) ≤ h := by
    refine (approxGKR_n1_add_le _ _).trans ?_
    have h1 : mvNorm1 (1 : MvPolynomial (Fin m) ℂ) ≤ 1 := by
      simpa using approxGKR_n1_C_le (σ := Fin m) 1
    have h2 : mvNorm1 (∑ t ∈ Finset.Ico 1 h,
        MvPolynomial.C (ρ j ^ t) * (MvPolynomial.X j : MvPolynomial (Fin m) ℂ) ^ (h - t))
        ≤ (h : ℝ) - 1 := by
      refine (approxGKR_n1_sum_le _ _).trans ?_
      calc _ ≤ ∑ t ∈ Finset.Ico 1 h, (1 : ℝ) := Finset.sum_le_sum fun t _ => by
            refine (approxGKR_n1_C_mul_le _ _).trans ?_
            rw [norm_pow]
            calc ‖ρ j‖ ^ t * _ ≤ 1 * 1 :=
                  mul_le_mul (pow_le_one₀ (norm_nonneg _) (hρ j)) (approxGKR_n1_X_pow_le _ _)
                    (approxGKR_n1_nonneg _) zero_le_one
              _ = 1 := one_mul 1
        _ = (h : ℝ) - 1 := by
          rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one, Nat.cast_sub hh,
            Nat.cast_one]
    linarith
  rw [norm_inv, Complex.norm_natCast]
  calc (h : ℝ)⁻¹ * _ ≤ (h : ℝ)⁻¹ * h := by gcongr
    _ = 1 := inv_mul_cancel₀ hh0

lemma approxGKR_n1_Psi (h : ℕ) (hh : 1 ≤ h) (m : ℕ) (ρ0 ρ1 : Fin m → ℂ) (c0 c1 : ℂ)
    (h0 : ∀ j, ‖ρ0 j‖ ≤ 1) (h1 : ∀ j, ‖ρ1 j‖ ≤ 1) (hc0 : ‖c0‖ ≤ 1) (hc1 : ‖c1‖ ≤ 1) :
    mvNorm1 (Psi h ρ0 ρ1 c0 c1) ≤ 2 := by
  unfold Psi
  refine (approxGKR_n1_add_le _ _).trans ?_
  have a0 := (approxGKR_n1_C_mul_le c0 (eqMv h ρ0)).trans
    (mul_le_mul hc0 (approxGKR_n1_eqMv h hh ρ0 h0) (approxGKR_n1_nonneg _) zero_le_one)
  have a1 := (approxGKR_n1_C_mul_le c1 (eqMv h ρ1)).trans
    (mul_le_mul hc1 (approxGKR_n1_eqMv h hh ρ1 h1) (approxGKR_n1_nonneg _) zero_le_one)
  linarith

/-! Equation (C.9). -/

lemma approxGKR_c9_item1 (W U R : ℝ) (wp wt a b Vu Vv : ℂ) (hwp : ‖wp‖ ≤ W) (hwt : ‖wt‖ ≤ W)
    (ha : ‖a‖ ≤ U) (hVv : ‖Vv‖ ≤ R) :
    ‖wp * ((a - Vu) + (b - Vv)) + wt * (a * b - Vu * Vv)‖ ≤
      W * (2 + U + R) * max ‖a - Vu‖ ‖b - Vv‖ := by
  set e := max ‖a - Vu‖ ‖b - Vv‖
  have hea : ‖a - Vu‖ ≤ e := le_max_left _ _
  have heb : ‖b - Vv‖ ≤ e := le_max_right _ _
  have hW : 0 ≤ W := (norm_nonneg _).trans hwp
  have hU : 0 ≤ U := (norm_nonneg _).trans ha
  have hR : 0 ≤ R := (norm_nonneg _).trans hVv
  have he : 0 ≤ e := (norm_nonneg _).trans hea
  have hid : a * b - Vu * Vv = a * (b - Vv) + Vv * (a - Vu) := by ring
  rw [hid]
  have h1 : ‖wp * ((a - Vu) + (b - Vv))‖ ≤ W * (2 * e) := by
    rw [norm_mul]
    exact mul_le_mul hwp ((norm_add_le _ _).trans (by linarith)) (norm_nonneg _) hW
  have h2 : ‖wt * (a * (b - Vv) + Vv * (a - Vu))‖ ≤ W * (U * e + R * e) := by
    rw [norm_mul]
    refine mul_le_mul hwt ((norm_add_le _ _).trans ?_) (norm_nonneg _) hW
    rw [norm_mul, norm_mul]
    exact add_le_add (mul_le_mul ha heb (norm_nonneg _) hU) (mul_le_mul hVv hea (norm_nonneg _) hR)
  calc _ ≤ _ := norm_add_le _ _
    _ ≤ W * (2 * e) + W * (U * e + R * e) := add_le_add h1 h2
    _ = W * (2 + U + R) * e := by ring

lemma approxGKR_norm_root (N a : ℕ) : ‖ApproxGKR.root N a‖ = 1 := by
  unfold ApproxGKR.root
  rw [Complex.norm_exp]
  have : (2 * Real.pi * Complex.I * (a : ℂ) / (N : ℂ)).re = 0 := by
    rw [show (2 * Real.pi * Complex.I * (a : ℂ) / (N : ℂ)) =
      ((2 * Real.pi * a / N : ℝ) : ℂ) * Complex.I by push_cast; ring]
    simp
  rw [this, Real.exp_zero]

lemma approxGKR_one_le_h (C : ApproxGKR.LayeredCircuit) : 1 ≤ C.h := Nat.one_le_two_pow

lemma approxGKR_n1_PsiAt (C : ApproxGKR.LayeredCircuit) {N : ℕ} (c : ApproxGKR.Coins C N)
    (i : ℕ) : ApproxGKR.mvNorm1 (ApproxGKR.PsiAt c i) ≤ 2 := by
  unfold ApproxGKR.PsiAt
  refine approxGKR_n1_Psi C.h (approxGKR_one_le_h C) _ _ _ _ _ ?_ ?_ (by simp) ?_
  · cases i with
    | zero => intro j; simp [ApproxGKR.rho0]
    | succ i => intro j; simp [ApproxGKR.rho0, ApproxGKR.uPt, approxGKR_norm_root]
  · cases i with
    | zero => intro j; simp [ApproxGKR.rho1]
    | succ i => intro j; simp [ApproxGKR.rho1, ApproxGKR.vPt, approxGKR_norm_root]
  · cases i with
    | zero => simp [ApproxGKR.coef1]
    | succ i => simp [ApproxGKR.coef1, ApproxGKR.lam, approxGKR_norm_root]

lemma approxGKR_w_le (C : ApproxGKR.LayeredCircuit) (δ BW : ℕ) (ext : ApproxGKR.ExtFamily C)
    {N : ℕ} (c : ApproxGKR.Coins C N) (i : ℕ) (ty : ApproxGKR.GateType)
    (hext : ApproxGKR.IsAdmissibleExt C δ BW i ty (ext i ty)) :
    ‖MvPolynomial.eval (ApproxGKR.gPt c i) (ApproxGKR.PsiAt c i) *
        MvPolynomial.eval (ApproxGKR.chal c i) (ext i ty)‖ ≤ ApproxGKR.constW BW := by
  rw [norm_mul, ApproxGKR.constW]
  have h1 := (approxGKR_eval_le (ApproxGKR.PsiAt c i) (ApproxGKR.gPt c i)
    (fun j => by simp [ApproxGKR.gPt, approxGKR_norm_root])).trans (approxGKR_n1_PsiAt C c i)
  have h2 := (approxGKR_eval_le (ext i ty) (ApproxGKR.chal c i)
    (fun j => by simp [ApproxGKR.chal, approxGKR_norm_root])).trans hext.2.2
  exact mul_le_mul h1 h2 (norm_nonneg _) zero_le_two

lemma approxGKR_Vt_le (C : ApproxGKR.LayeredCircuit) (x : ApproxGKR.InputList) (BV : ℕ)
    (hval : ApproxGKR.GateBound C x BV) (i : ℕ) (hi : i < C.L) (z : Fin (C.m (i + 1)) → ℂ)
    (hz : ∀ j, ‖z j‖ ≤ 1) :
    ‖MvPolynomial.eval z (ApproxGKR.Vt C x (i + 1))‖ ≤ ApproxGKR.constR C.h C.mMax BV := by
  refine (approxGKR_eval_le _ z hz).trans ?_
  refine (approxGKR_n1_extension C.h (approxGKR_one_le_h C) _ _ _ (hval (i + 1) (by omega))).trans ?_
  rw [ApproxGKR.constR]
  refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have hm : C.m (i + 1) ≤ C.mMax :=
    Finset.le_sup (f := C.m) (Finset.mem_range.mpr (by omega))
  exact_mod_cast Nat.pow_le_pow_right (approxGKR_one_le_h C) hm

theorem solution :
    (∀ (W U R : ℝ) (wp wt a b Vu Vv : ℂ), ‖wp‖ ≤ W → ‖wt‖ ≤ W → ‖a‖ ≤ U → ‖Vv‖ ≤ R →
      ‖wp * ((a - Vu) + (b - Vv)) + wt * (a * b - Vu * Vv)‖ ≤
        W * (2 + U + R) * max ‖a - Vu‖ ‖b - Vv‖) ∧
    (∀ (C : ApproxGKR.LayeredCircuit) (δ BV BW : ℕ) (ext : ApproxGKR.ExtFamily C)
      (x : ApproxGKR.InputList) (N : ℕ) (c : ApproxGKR.Coins C N) (i : ℕ),
      (∀ i' < C.L, ∀ ty, ApproxGKR.IsAdmissibleExt C δ BW i' ty (ext i' ty)) →
      ApproxGKR.GateBound C x BV →
      i < C.L →
      ‖ApproxGKR.wplus ext c i‖ ≤ ApproxGKR.constW BW ∧
      ‖ApproxGKR.wtimes ext c i‖ ≤ ApproxGKR.constW BW ∧
      ‖MvPolynomial.eval (ApproxGKR.uPt c i) (ApproxGKR.Vt C x (i + 1))‖ ≤
        ApproxGKR.constR C.h C.mMax BV ∧
      ‖MvPolynomial.eval (ApproxGKR.vPt c i) (ApproxGKR.Vt C x (i + 1))‖ ≤
        ApproxGKR.constR C.h C.mMax BV) := by
  refine ⟨approxGKR_c9_item1, fun C δ BV BW ext x N c i hext hval hi => ⟨?_, ?_, ?_, ?_⟩⟩
  · exact approxGKR_w_le C δ BW ext c i _ (hext i hi _)
  · exact approxGKR_w_le C δ BW ext c i _ (hext i hi _)
  · exact approxGKR_Vt_le C x BV hval i hi _ (fun j => by simp [ApproxGKR.uPt, approxGKR_norm_root])
  · exact approxGKR_Vt_le C x BV hval i hi _ (fun j => by simp [ApproxGKR.vPt, approxGKR_norm_root])
