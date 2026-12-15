-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intakethird100.P84.classicalEqualityIffMarkov
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T04:03:52.041649+00:00
-- url     : https://prove2.me/submissions/d4511708-e99e-4753-bc2e-bbd1328d1764

import Definitions.hex_03.hex_a5.Def_QAlgorithms_Papers_Independent_Intakethird100_P84

noncomputable section

open QAlgorithms QAlgorithms.Papers.Independent.Intakethird100.P84

open scoped Matrix ComplexConjugate ComplexOrder

attribute [local instance] Classical.propDecidable Classical.decEq

open QAlgorithms.Papers.Independent.Renew46.P35 (traceAdjoint)

open QAlgorithms.Papers.Independent.Dependency50.P21 (imaginaryPower marginalAB)

open Matrix

lemma sum_eig_eq {n : Type*} [Fintype n] [DecidableEq n] (A U : Matrix n n ℂ)
    (hU : U ∈ Matrix.unitaryGroup n ℂ) (d : n → ℝ)
    (hA : A = U * diagonal (fun i => (d i : ℂ)) * Uᴴ) (hH : A.IsHermitian) (g : ℝ → ℝ) :
    ∑ i, g (hH.eigenvalues i) = ∑ i, g (d i) := by
  have hc : A.charpoly = ∏ i, (Polynomial.X - Polynomial.C ((d i : ℝ) : ℂ)) := by
    rw [hA, charpoly_mul_comm, ← mul_assoc]
    have : Uᴴ * U = 1 := by
      have := (Matrix.mem_unitaryGroup_iff').1 hU
      simpa [Matrix.star_eq_conjTranspose] using this
    rw [this, one_mul, charpoly_diagonal]
  have hr : A.charpoly.roots = Multiset.map (fun i => ((d i : ℝ) : ℂ)) Finset.univ.val := by
    rw [hc, Polynomial.roots_prod]
    · simp
    · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
  have h2 := hH.roots_charpoly_eq_eigenvalues
  rw [hr] at h2
  have h3 := congrArg (fun s : Multiset ℂ => (s.map (fun z => g z.re)).sum) h2
  simp only [Multiset.map_map] at h3
  have e1 : ∀ (h : n → ℝ), ∑ i, g (h i) = (Multiset.map (fun i => g (h i)) Finset.univ.val).sum := fun h => rfl
  rw [e1, e1]
  simpa [Function.comp_def] using h3.symm

lemma trace_cfc_eq {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) (hH : A.IsHermitian)
    (f : ℝ → ℝ) : (cfc f A).trace = ∑ i, ((f (hH.eigenvalues i) : ℝ) : ℂ) := by
  rw [hH.cfc_eq f, IsHermitian.cfc, Unitary.conjStarAlgAut_apply, trace_mul_cycle]
  have : (star (hH.eigenvectorUnitary : Matrix n n ℂ)) * (hH.eigenvectorUnitary : Matrix n n ℂ)
      = 1 := Unitary.coe_star_mul_self _
  rw [this, one_mul, trace_diagonal]
  rfl

lemma vn_mul_log {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) (hH : A.IsHermitian) :
    vnEntropy A * Real.log 2 = ∑ i, Real.negMulLog (hH.eigenvalues i) := by
  unfold vnEntropy
  rw [trace_cfc_eq A hH]
  rw [Complex.re_sum]
  simp only [Complex.ofReal_re]
  rw [neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h2 : Real.log 2 ≠ 0 := by positivity
  simp only [Real.negMulLog, Real.logb]
  field_simp

lemma vn_decomp {n : Type*} [Fintype n] [DecidableEq n] (A U : Matrix n n ℂ)
    (hU : U ∈ Matrix.unitaryGroup n ℂ) (d : n → ℝ)
    (hA : A = U * diagonal (fun i => (d i : ℂ)) * Uᴴ) :
    vnEntropy A * Real.log 2 = ∑ i, Real.negMulLog (d i) := by
  have hH : A.IsHermitian := by
    rw [hA]
    unfold IsHermitian
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, diagonal_conjTranspose,
      ← mul_assoc]
    congr 3
    ext i
    simp
  rw [vn_mul_log A hH, sum_eig_eq A U hU d hA hH]



lemma vn_diagonal {α : Type*} [Fintype α] [DecidableEq α] (d : α → ℝ) :
    vnEntropy (diagonal fun i => ((d i : ℝ) : ℂ)) * Real.log 2 =
      ∑ i, Real.negMulLog (d i) :=
  vn_decomp _ 1 (Submonoid.one_mem _) d (by simp)

section core
variable {I J K : Type*} [Fintype I] [Fintype J] [Fintype K] [Nonempty I] [Nonempty J] [Nonempty K]

def q12 (p : I × (J × K) → ℝ) (i : I) (j : J) : ℝ := ∑ k, p (i, (j, k))
def q23 (p : I × (J × K) → ℝ) (j : J) (k : K) : ℝ := ∑ i, p (i, (j, k))
def q2 (p : I × (J × K) → ℝ) (j : J) : ℝ := ∑ i, ∑ k, p (i, (j, k))

lemma sum12 (p : I × (J × K) → ℝ) (f : I × J → ℝ) :
    ∑ a, p a * f (a.1, a.2.1) = ∑ ij : I × J, q12 p ij.1 ij.2 * f ij := by
  simp [Fintype.sum_prod_type, Finset.sum_mul, q12]

lemma sum23 (p : I × (J × K) → ℝ) (f : J × K → ℝ) :
    ∑ a, p a * f a.2 = ∑ jk : J × K, q23 p jk.1 jk.2 * f jk := by
  simp only [Fintype.sum_prod_type, Finset.sum_mul, q23]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]

lemma sum2 (p : I × (J × K) → ℝ) (f : J → ℝ) :
    ∑ a, p a * f a.2.1 = ∑ j : J, q2 p j * f j := by
  simp only [Fintype.sum_prod_type, Finset.sum_mul, q2]
  rw [Finset.sum_comm]

lemma q2_eq (p : I × (J × K) → ℝ) (j : J) : q2 p j = ∑ k, q23 p j k := by
  simp only [q2, q23]; exact Finset.sum_comm

lemma q2_eq' (p : I × (J × K) → ℝ) (j : J) : q2 p j = ∑ i, q12 p i j := rfl

lemma core (p : I × (J × K) → ℝ) (hpos : ∀ a, 0 < p a) (hsum : ∑ a, p a = 1) :
    (∑ a, Real.negMulLog (p a) + ∑ j, Real.negMulLog (q2 p j) =
      ∑ ij : I × J, Real.negMulLog (q12 p ij.1 ij.2) + ∑ jk : J × K, Real.negMulLog (q23 p jk.1 jk.2)) ↔
    ∀ a : I × (J × K), p a = q12 p a.1 a.2.1 * q23 p a.2.1 a.2.2 / q2 p a.2.1 := by
  have h12 : ∀ i j, 0 < q12 p i j := fun i j =>
    Finset.sum_pos (fun k _ => hpos _) Finset.univ_nonempty
  have h23 : ∀ j k, 0 < q23 p j k := fun j k =>
    Finset.sum_pos (fun i _ => hpos _) Finset.univ_nonempty
  have h2 : ∀ j, 0 < q2 p j := fun j =>
    Finset.sum_pos (fun i _ => Finset.sum_pos (fun k _ => hpos _) Finset.univ_nonempty) Finset.univ_nonempty
  set r : I × (J × K) → ℝ := fun a => q12 p a.1 a.2.1 * q23 p a.2.1 a.2.2 / q2 p a.2.1 with hr
  have hrpos : ∀ a, 0 < r a := fun a => div_pos (mul_pos (h12 _ _) (h23 _ _)) (h2 _)
  have hrsum : ∑ a, r a = 1 := by
    have : ∑ a, r a = ∑ j, q2 p j := by
      simp only [hr, Fintype.sum_prod_type]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      have : ∑ x, ∑ y, q12 p x j * q23 p j y / q2 p j
          = (∑ x, q12 p x j) * (∑ y, q23 p j y) / q2 p j := by
        simp [Finset.sum_mul_sum, Finset.sum_div]
      rw [this, ← q2_eq', ← q2_eq]
      have := (h2 j).ne'
      field_simp
    rw [this]
    have := sum2 p (fun _ => 1)
    simpa [hsum] using this.symm
  have key : ∑ a, p a * Real.log (p a / r a) =
      (∑ ij : I × J, Real.negMulLog (q12 p ij.1 ij.2) + ∑ jk : J × K, Real.negMulLog (q23 p jk.1 jk.2))
      - (∑ a, Real.negMulLog (p a) + ∑ j, Real.negMulLog (q2 p j)) := by
    have e : ∀ a, p a * Real.log (p a / r a) =
        p a * Real.log (p a) - p a * Real.log (q12 p a.1 a.2.1) - p a * Real.log (q23 p a.2.1 a.2.2)
          + p a * Real.log (q2 p a.2.1) := by
      intro a
      have := hpos a; have := h12 a.1 a.2.1; have := h23 a.2.1 a.2.2; have := h2 a.2.1
      simp only [hr]
      rw [Real.log_div (hpos a).ne' (hrpos a).ne', hr]
      simp only
      rw [Real.log_div (mul_pos (h12 _ _) (h23 _ _)).ne' (h2 _).ne', Real.log_mul (h12 _ _).ne' (h23 _ _).ne']
      ring
    simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have a1 := sum12 p (fun ij => Real.log (q12 p ij.1 ij.2))
    have a2 := sum23 p (fun jk => Real.log (q23 p jk.1 jk.2))
    have a3 := sum2 p (fun j => Real.log (q2 p j))
    simp only at a1 a2 a3
    rw [a1, a2, a3]
    simp only [Real.negMulLog, neg_mul, Finset.sum_neg_distrib]
    ring
  have hle : ∀ a, 0 ≤ r a - p a - p a * Real.log (r a / p a) := by
    intro a
    have hp := hpos a
    have := Real.log_le_sub_one_of_pos (div_pos (hrpos a) hp)
    have h3 : p a * Real.log (r a / p a) ≤ p a * (r a / p a - 1) := mul_le_mul_of_nonneg_left this hp.le
    have h4 : p a * (r a / p a - 1) = r a - p a := by field_simp
    linarith
  have hL : ∑ a, p a * Real.log (p a / r a) = ∑ a, (r a - p a - p a * Real.log (r a / p a)) := by
    have e1 : ∑ a, (r a - p a - p a * Real.log (r a / p a)) = ∑ a, r a - ∑ a, p a - ∑ a, p a * Real.log (r a / p a) := by
      simp [Finset.sum_sub_distrib]
    rw [e1, hrsum, hsum]
    have : ∀ a, p a * Real.log (p a / r a) = - (p a * Real.log (r a / p a)) := by
      intro a
      rw [Real.log_div (hpos a).ne' (hrpos a).ne', Real.log_div (hrpos a).ne' (hpos a).ne']; ring
    simp [this]
  constructor
  · intro h
    have h0 : ∑ a, (r a - p a - p a * Real.log (r a / p a)) = 0 := by
      rw [← hL, key]; linarith
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ => hle a)).1 h0
    intro a
    have ha := this a (Finset.mem_univ a)
    by_contra hne
    have hx : r a / p a ≠ 1 := by
      intro h1
      apply hne
      have := (div_eq_one_iff_eq (hpos a).ne').1 h1
      exact this.symm
    have hlt := Real.log_lt_sub_one_of_pos (div_pos (hrpos a) (hpos a)) hx
    have h3 : p a * Real.log (r a / p a) < p a * (r a / p a - 1) := mul_lt_mul_of_pos_left hlt (hpos a)
    have h4 : p a * (r a / p a - 1) = r a - p a := by have := (hpos a).ne'; field_simp
    linarith
  · intro h
    have h0 : ∑ a, p a * Real.log (p a / r a) = 0 := by
      refine Finset.sum_eq_zero fun a _ => ?_
      have : p a / r a = 1 := by rw [div_eq_one_iff_eq (hrpos a).ne']; exact h a
      simp [this]
    rw [key] at h0; linarith
end core

lemma diag_traceRight {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] (p : ι × κ → ℝ) :
    traceRight (Matrix.diagonal fun ij => ((p ij : ℝ) : ℂ)) =
      Matrix.diagonal fun i => (((∑ j, p (i, j) : ℝ)) : ℂ) := by
  ext i i'
  by_cases h : i = i'
  · subst h; simp [traceRight, diagonal_apply]
  · simp [traceRight, diagonal_apply, h]

lemma diag_traceLeft {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] (p : ι × κ → ℝ) :
    traceLeft (Matrix.diagonal fun ij => ((p ij : ℝ) : ℂ)) =
      Matrix.diagonal fun j => (((∑ i, p (i, j) : ℝ)) : ℂ) := by
  ext j j'
  by_cases h : j = j'
  · subst h; simp [traceLeft, diagonal_apply]
  · simp [traceLeft, diagonal_apply, h]

theorem solution {I J K : Type*}
    [Fintype I] [Fintype J] [Fintype K]
    [Nonempty I] [Nonempty J] [Nonempty K]
    (p : I × (J × K) → ℝ) (hpos : ∀ a, 0 < p a) (hsum : ∑ a, p a = 1) :
    let rho : Matrix (I × (J × K)) (I × (J × K)) ℂ :=
      Matrix.diagonal (fun a => (p a : ℂ))
    (vnEntropy rho + vnEntropy (traceRight (traceLeft rho)) =
      vnEntropy (marginalAB rho) + vnEntropy (traceLeft rho)) ↔
    ∀ i j k, p (i, (j, k)) / (∑ l : K, p (i, (j, l))) =
      (∑ a : I, p (a, (j, k))) / (∑ a : I, ∑ l : K, p (a, (j, l))) := by
  intro rho
  have hL : traceLeft rho = Matrix.diagonal fun jk : J × K => ((q23 p jk.1 jk.2 : ℝ) : ℂ) :=
    by rw [show rho = Matrix.diagonal (fun a : I × (J × K) => ((p a : ℝ) : ℂ)) from rfl, diag_traceLeft]; rfl
  have hR : traceRight (traceLeft rho) = Matrix.diagonal fun j : J => ((q2 p j : ℝ) : ℂ) := by
    rw [hL, diag_traceRight (fun jk : J × K => q23 p jk.1 jk.2)]
    congr 1; ext j; rw [q2_eq]
  have hM : marginalAB rho = Matrix.diagonal fun ij : I × J => ((q12 p ij.1 ij.2 : ℝ) : ℂ) := by
    ext ⟨i, j⟩ ⟨i', j'⟩
    simp only [marginalAB, rho, diagonal_apply, q12]
    by_cases h : i = i' ∧ j = j'
    · obtain ⟨rfl, rfl⟩ := h
      simp
    · rw [if_neg (by simpa using h)]
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [if_neg]
      intro h'
      simp only [Prod.mk.injEq] at h'
      exact h ⟨h'.1, h'.2.1⟩
  have hlog : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have e1 : vnEntropy rho * Real.log 2 = ∑ a, Real.negMulLog (p a) := vn_diagonal p
  have e2 := vn_diagonal (fun j : J => q2 p j)
  have e3 := vn_diagonal (fun ij : I × J => q12 p ij.1 ij.2)
  have e4 := vn_diagonal (fun jk : J × K => q23 p jk.1 jk.2)
  rw [← hR] at e2
  rw [← hM] at e3
  rw [← hL] at e4
  have hiff : (vnEntropy rho + vnEntropy (traceRight (traceLeft rho)) =
      vnEntropy (marginalAB rho) + vnEntropy (traceLeft rho)) ↔
      (∑ a, Real.negMulLog (p a) + ∑ j, Real.negMulLog (q2 p j) =
      ∑ ij : I × J, Real.negMulLog (q12 p ij.1 ij.2) + ∑ jk : J × K, Real.negMulLog (q23 p jk.1 jk.2)) := by
    rw [← e1, ← e2, ← e3, ← e4, ← add_mul, ← add_mul]
    exact (mul_left_inj' hlog.ne').symm
  rw [hiff, core p hpos hsum]
  have h12 : ∀ i j, 0 < q12 p i j := fun i j =>
    Finset.sum_pos (fun k _ => hpos _) Finset.univ_nonempty
  have h23 : ∀ j k, 0 < q23 p j k := fun j k =>
    Finset.sum_pos (fun i _ => hpos _) Finset.univ_nonempty
  have h2 : ∀ j, 0 < q2 p j := fun j =>
    Finset.sum_pos (fun i _ => Finset.sum_pos (fun k _ => hpos _) Finset.univ_nonempty) Finset.univ_nonempty
  constructor
  · intro h i j k
    have := h (i, (j, k))
    simp only at this
    have a1 : (∑ l : K, p (i, (j, l))) = q12 p i j := rfl
    have a2 : (∑ a : I, p (a, (j, k))) = q23 p j k := rfl
    have a3 : (∑ a : I, ∑ l : K, p (a, (j, l))) = q2 p j := rfl
    rw [a1, a2, a3]
    have := (h12 i j).ne'; have := (h2 j).ne'
    rw [div_eq_div_iff (h12 i j).ne' (h2 j).ne']
    rw [‹p (i, (j, k)) = _›]
    field_simp
  · intro h a
    obtain ⟨i, j, k⟩ := a
    have := h i j k
    have a1 : (∑ l : K, p (i, (j, l))) = q12 p i j := rfl
    have a2 : (∑ a : I, p (a, (j, k))) = q23 p j k := rfl
    have a3 : (∑ a : I, ∑ l : K, p (a, (j, l))) = q2 p j := rfl
    rw [a1, a2, a3, div_eq_div_iff (h12 i j).ne' (h2 j).ne'] at this
    simp only
    rw [eq_div_iff (h2 j).ne']
    linarith
