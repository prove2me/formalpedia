-- Prove2me | solution 1 for QMCTriFree.Circuit.lemma_18
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-12T14:31:43.82733+00:00
-- url     : https://prove2.me/submissions/465357f5-ca71-48f5-98a1-825f1cb5beb6

import Mathlib
import Definitions.hex_09.hex_21.Def_QMCTriFree_Circuit_Algorithm
import Theorems.hex_66.hex_06.Thm_QMCTriFree_Circuit_lemma_7
import Theorems.hex_05.hex_89.Thm_QMCTriFree_Circuit_corollary_8
import Theorems.hex_c3.hex_fa.Thm_QMCTriFree_Circuit_lemma_12
noncomputable section
open QMCTriFree.Circuit QMCProduct.HalfApprox Matrix
namespace QTriBounds
/- The two-site Pauli inequalities are adapted from kmehltretter82's Prove2Me
submission cb0e8ed9-86be-46e8-bddc-ee1478948961 for Lemma 7, Apache-2.0. -/
private lemma pauli1_herm (a : Fin 4) : (pauli1 a).IsHermitian := by
  fin_cases a <;> ext i j <;> cases i <;> cases j <;>
    simp [pauli1, QAlgorithms.pauliX, QAlgorithms.pauliY, QAlgorithms.pauliZ]

private lemma pauli1_sq (a : Fin 4) : pauli1 a * pauli1 a = 1 := by
  fin_cases a <;> ext i j <;> cases i <;> cases j <;>
    simp [pauli1, QAlgorithms.pauliX, QAlgorithms.pauliY, QAlgorithms.pauliZ, Matrix.mul_apply]

private lemma pauliOp_herm {n : ℕ} (s : PauliString n) : (pauliOp s).IsHermitian := by
  ext x y
  simp only [pauliOp, QAlgorithms.kronAll, Matrix.conjTranspose_apply, Matrix.of_apply,
    Complex.star_def, map_prod]
  refine Finset.prod_congr rfl fun q _ => ?_
  have h := congr_fun (congr_fun (pauli1_herm (s q)) (x q)) (y q)
  simpa [Matrix.conjTranspose_apply] using h

private lemma kronAll_mul {n : ℕ} (f g : Fin n → Matrix Bool Bool ℂ) :
    QAlgorithms.kronAll f * QAlgorithms.kronAll g = QAlgorithms.kronAll (fun q => f q * g q) := by
  ext x z
  simp only [QAlgorithms.kronAll, Matrix.mul_apply, Matrix.of_apply]
  have hterm : ∀ y : QAlgorithms.Qubits n,
      (∏ q : Fin n, f q (x q) (y q)) * (∏ q : Fin n, g q (y q) (z q)) =
      ∏ q : Fin n, (f q (x q) (y q) * g q (y q) (z q)) :=
    fun y => (Finset.prod_mul_distrib).symm
  simp_rw [hterm]
  symm
  exact Fintype.prod_sum fun q b => f q (x q) b * g q b (z q)

private lemma pauliOp_mul {n : ℕ} (s t : PauliString n) :
    pauliOp s * pauliOp t = QAlgorithms.kronAll (fun q => pauli1 (s q) * pauli1 (t q)) := by
  unfold pauliOp
  exact kronAll_mul _ _

private lemma idStr_deg {n : ℕ} : pauliDegree (idStr n) ≤ 2 := by
  simp [pauliDegree, idStr]

private lemma pairStr_deg {n : ℕ} (a : Fin 4) (i j : Fin n) : pauliDegree (pairStr a i j) ≤ 2 := by
  unfold pauliDegree pairStr
  have hsub : (Finset.univ.filter fun t : Fin n => (if t = i ∨ t = j then a else 0) ≠ 0) ⊆
      ({i, j} : Finset (Fin n)) := by
    intro t ht
    rw [Finset.mem_filter] at ht
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_contra h
    push Not at h
    simp [h.1, h.2] at ht
  exact (Finset.card_le_card hsub).trans (Finset.card_le_two)

private def idP2 (n : ℕ) : P2 n := ⟨idStr n, idStr_deg⟩
private def pairP2 {n : ℕ} (a : Fin 4) (i j : Fin n) : P2 n := ⟨pairStr a i j, pairStr_deg a i j⟩

private lemma entry_id_pair {n : ℕ} (M : Matrix (P2 n) (P2 n) ℝ) (a : Fin 4) (i j : Fin n) :
    entry M (idStr n) (pairStr a i j) = M (idP2 n) (pairP2 a i j) := by
  simp [entry, idP2, pairP2, idStr_deg, pairStr_deg]

private lemma pauliOp_id {n : ℕ} : pauliOp (idStr n) = 1 := by
  ext x y
  simp only [pauliOp, idStr, QAlgorithms.kronAll, Matrix.of_apply, pauli1, ↓reduceIte,
    Matrix.one_apply]
  by_cases h : x = y
  · subst h; simp
  · simp only [if_neg h]
    obtain ⟨q, hq⟩ : ∃ q : Fin n, x q ≠ y q := by
      by_contra hall; push Not at hall; exact h (funext hall)
    exact Finset.prod_eq_zero (Finset.mem_univ q) (if_neg hq)

private lemma pauli1_offdiag_mul (a b c : Fin 4)
    (h : (a = 1 ∧ b = 2 ∧ c = 3) ∨ (a = 2 ∧ b = 1 ∧ c = 3) ∨
         (a = 2 ∧ b = 3 ∧ c = 1) ∨ (a = 3 ∧ b = 2 ∧ c = 1) ∨
         (a = 3 ∧ b = 1 ∧ c = 2) ∨ (a = 1 ∧ b = 3 ∧ c = 2)) :
    ∃ s : ℂ, (s = Complex.I ∨ s = -Complex.I) ∧ pauli1 a * pauli1 b = s • pauli1 c := by
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · refine ⟨Complex.I, Or.inl rfl, ?_⟩
    ext x y; cases x <;> cases y <;> simp [pauli1, QAlgorithms.pauliX, QAlgorithms.pauliY, QAlgorithms.pauliZ, Matrix.mul_apply]
  · refine ⟨-Complex.I, Or.inr rfl, ?_⟩
    ext x y; cases x <;> cases y <;> simp [pauli1, QAlgorithms.pauliX, QAlgorithms.pauliY, QAlgorithms.pauliZ, Matrix.mul_apply]
  · refine ⟨Complex.I, Or.inl rfl, ?_⟩
    ext x y; cases x <;> cases y <;> simp [pauli1, QAlgorithms.pauliX, QAlgorithms.pauliY, QAlgorithms.pauliZ, Matrix.mul_apply]
  · refine ⟨-Complex.I, Or.inr rfl, ?_⟩
    ext x y; cases x <;> cases y <;> simp [pauli1, QAlgorithms.pauliX, QAlgorithms.pauliY, QAlgorithms.pauliZ, Matrix.mul_apply]
  · refine ⟨Complex.I, Or.inl rfl, ?_⟩
    ext x y; cases x <;> cases y <;> simp [pauli1, QAlgorithms.pauliX, QAlgorithms.pauliY, QAlgorithms.pauliZ, Matrix.mul_apply]
  · refine ⟨-Complex.I, Or.inr rfl, ?_⟩
    ext x y; cases x <;> cases y <;> simp [pauli1, QAlgorithms.pauliX, QAlgorithms.pauliY, QAlgorithms.pauliZ, Matrix.mul_apply]

private lemma pauliOp_pair_mul_diff_same_edge {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    (a b c : Fin 4)
    (h : (a = 1 ∧ b = 2 ∧ c = 3) ∨ (a = 2 ∧ b = 1 ∧ c = 3) ∨
         (a = 2 ∧ b = 3 ∧ c = 1) ∨ (a = 3 ∧ b = 2 ∧ c = 1) ∨
         (a = 3 ∧ b = 1 ∧ c = 2) ∨ (a = 1 ∧ b = 3 ∧ c = 2)) :
    (pauliOp (pairStr a i j))ᴴ * pauliOp (pairStr b i j) =
      -((pauliOp (idStr n))ᴴ * pauliOp (pairStr c i j)) := by
  obtain ⟨s, hs, hmul⟩ := pauli1_offdiag_mul a b c h
  rw [(pauliOp_herm _).eq, (pauliOp_herm _).eq, pauliOp_id, one_mul, pauliOp_mul]
  ext x z
  simp only [QAlgorithms.kronAll, pauliOp, Matrix.of_apply, Matrix.neg_apply]
  have hterm : ∀ q : Fin n,
      (pauli1 (pairStr a i j q) * pauli1 (pairStr b i j q)) (x q) (z q) =
      (if q = i ∨ q = j then s else 1) * pauli1 (pairStr c i j q) (x q) (z q) := by
    intro q
    simp only [pairStr]
    by_cases hq : q = i ∨ q = j
    · simp [hq, hmul]
    · simp [hq, pauli1]
  simp_rw [hterm, Finset.prod_mul_distrib]
  have hprod : (∏ q : Fin n, if q = i ∨ q = j then s else 1) = -1 := by
    have hfilt : (Finset.univ.filter fun q : Fin n => q = i ∨ q = j) = {i, j} := by
      ext q; simp
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, hfilt, Finset.prod_pair hij]
    rcases hs with rfl | rfl <;> simp
  rw [hprod, neg_one_mul]

private lemma sum_pair_le_one {n : ℕ} (M : Matrix (P2 n) (P2 n) ℝ) (hM : IsFeasible M)
    {j k : Fin n} (hjk : j ≠ k) :
    M (idP2 n) (pairP2 1 j k) + M (idP2 n) (pairP2 2 j k) + M (idP2 n) (pairP2 3 j k) ≤ 1 := by
  let u : P2 n → ℝ := fun A =>
    (if A = idP2 n then 1 else 0) -
    (if A = pairP2 1 j k then 1 else 0) -
    (if A = pairP2 2 j k then 1 else 0) -
    (if A = pairP2 3 j k then 1 else 0)
  let u_fs : P2 n →₀ ℝ := Finsupp.onFinset Finset.univ u (fun _ _ => Finset.mem_univ _)
  have hnn : 0 ≤ star u ⬝ᵥ (M *ᵥ u) := by
    have h := hM.1.2 u_fs
    simpa [u_fs, Finsupp.sum_fintype, dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc] using h
  have h12 : pairP2 1 j k ≠ pairP2 2 j k := by
    intro h; have := congr_fun (congrArg Subtype.val h) j; simp [pairP2, pairStr] at this
  have h13 : pairP2 1 j k ≠ pairP2 3 j k := by
    intro h; have := congr_fun (congrArg Subtype.val h) j; simp [pairP2, pairStr] at this
  have h23 : pairP2 2 j k ≠ pairP2 3 j k := by
    intro h; have := congr_fun (congrArg Subtype.val h) j; simp [pairP2, pairStr] at this
  have h01 : idP2 n ≠ pairP2 1 j k := by
    intro h; have := congr_fun (congrArg Subtype.val h) j; simp [idP2, pairP2, idStr, pairStr] at this
  have h02 : idP2 n ≠ pairP2 2 j k := by
    intro h; have := congr_fun (congrArg Subtype.val h) j; simp [idP2, pairP2, idStr, pairStr] at this
  have h03 : idP2 n ≠ pairP2 3 j k := by
    intro h; have := congr_fun (congrArg Subtype.val h) j; simp [idP2, pairP2, idStr, pairStr] at this
  have hsym : ∀ A B : P2 n, M A B = M B A := fun A B => by
    have := congr_fun (congr_fun hM.1.1.eq B) A
    simpa [Matrix.conjTranspose_apply] using this
  have hdiag : ∀ A : P2 n, M A A = 1 := hM.2.2.2.2
  have hoff : ∀ a b c : Fin 4,
      ((a = 1 ∧ b = 2 ∧ c = 3) ∨ (a = 2 ∧ b = 1 ∧ c = 3) ∨
       (a = 2 ∧ b = 3 ∧ c = 1) ∨ (a = 3 ∧ b = 2 ∧ c = 1) ∨
       (a = 3 ∧ b = 1 ∧ c = 2) ∨ (a = 1 ∧ b = 3 ∧ c = 2)) →
      M (pairP2 a j k) (pairP2 b j k) = -M (idP2 n) (pairP2 c j k) :=
    fun a b c h => hM.2.2.1 _ _ _ _ (pauliOp_pair_mul_diff_same_edge hjk a b c h)
  have hexp : star u ⬝ᵥ (M *ᵥ u) =
      4 - 4 * (M (idP2 n) (pairP2 1 j k) + M (idP2 n) (pairP2 2 j k) + M (idP2 n) (pairP2 3 j k)) := by
    simp only [dotProduct, Matrix.mulVec, star_trivial, u]
    have hS : ∀ f : P2 n → ℝ,
        (∑ A : P2 n, ((if A = idP2 n then 1 else 0) - (if A = pairP2 1 j k then 1 else 0) -
          (if A = pairP2 2 j k then 1 else 0) - (if A = pairP2 3 j k then 1 else 0)) * f A) =
        f (idP2 n) - f (pairP2 1 j k) - f (pairP2 2 j k) - f (pairP2 3 j k) := by
      intro f
      simp only [sub_mul, one_mul, zero_mul, ite_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]
    have hS' : ∀ f : P2 n → ℝ,
        (∑ A : P2 n, f A * ((if A = idP2 n then 1 else 0) - (if A = pairP2 1 j k then 1 else 0) -
          (if A = pairP2 2 j k then 1 else 0) - (if A = pairP2 3 j k then 1 else 0))) =
        f (idP2 n) - f (pairP2 1 j k) - f (pairP2 2 j k) - f (pairP2 3 j k) := by
      intro f
      simp_rw [mul_comm (f _)]
      exact hS f
    rw [hS]
    simp_rw [hS', hdiag]
    rw [hsym (pairP2 1 j k) (idP2 n), hsym (pairP2 2 j k) (idP2 n),
      hsym (pairP2 3 j k) (idP2 n),
      hoff 1 2 3 (Or.inl ⟨rfl, rfl, rfl⟩),
      hoff 2 1 3 (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)),
      hoff 2 3 1 (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))),
      hoff 3 2 1 (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))),
      hoff 3 1 2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))),
      hoff 1 3 2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)))))]
    ring
  linarith


variable {n : ℕ} {M : Matrix (P2 n) (P2 n) ℝ} {w : Fin n → Fin n → ℝ}
  {β : ℝ} {i j : Fin n}

lemma x_bounds (hM : IsFeasible M) (hij : i ≠ j) (hwij : w i j ≠ 0) :
    xval M i j ∈ Set.Icc (-1:ℝ) 1 := by
  constructor
  · rw [xval, entry_id_pair, entry_id_pair, entry_id_pair]
    linarith [sum_pair_le_one M hM hij]
  have hh := lemma_7 w M hM i {j} (by simp [nbrs, hij.symm, hwij])
  simpa using hh

lemma x_symm (M : Matrix (P2 n) (P2 n) ℝ) (i j : Fin n) :
    xval M i j = xval M j i := by
  have hh (a : Fin 4) : pairStr a i j = pairStr a j i := by funext; simp [pairStr, or_comm]
  rw [xval, xval, hh, hh, hh]

lemma theta_symm (β : ℝ) (M : Matrix (P2 n) (P2 n) ℝ) (i j : Fin n) :
    thetaOf β M i j = thetaOf β M j i := by simp only [thetaOf, x_symm M i j]

lemma E_pos (v : Fin n → Fin 3 → ℝ) (hv : ∀ k, v k ⬝ᵥ v k = 1) (i j : Fin n) :
    0 ≤ Eij v i j := by
  have h := cross_dot_cross (v i) (v j) (v i) (v j)
  rw [hv,hv,dotProduct_comm (v j) (v i)] at h
  have hnn : 0 ≤ (v i ⨯₃ v j) ⬝ᵥ (v i ⨯₃ v j) :=
    Finset.sum_nonneg (fun _ _ => mul_self_nonneg _)
  unfold Eij; nlinarith

def nb (w : Fin n → Fin n → ℝ) (M : Matrix (P2 n) (P2 n) ℝ) (β : ℝ) (i j : Fin n) :=
  ∏ k ∈ (nbrs w i).erase j, Real.cos (2 * thetaOf β M i k)

lemma nb_bound (hw : IsWeightedGraph w) (hM : IsFeasible M)
    (hb : 0 ≤ β) (hb' : β ≤ 1) (hij : i ≠ j) (hwij : w i j ≠ 0) :
    Real.sqrt (1 - β^2 * (1-xval M i j)^2) ≤ nb w M β i j ∧
    (xval M i j < 0 → Real.sqrt (1-β^2) ≤ nb w M β i j) := by
  have he : nb w M β i j =
      ∏ k ∈ ((nbrs w i).erase j).filter (fun k => 0 ≤ xval M i k),
        Real.sqrt (1 - β ^ 2 * xval M i k ^ 2) := by
    rw [Finset.prod_filter,nb]
    apply Finset.prod_congr rfl
    intro k _
    unfold thetaOf
    split
    · rw [← mul_assoc, show (2:ℝ)*(1/2) = 1 by norm_num, one_mul, Real.cos_arcsin, mul_pow]
    simp
  rw [he]
  obtain ⟨h1,h2⟩ := corollary_8 w hw M hM i j hij hwij β hb hb'
  refine ⟨h2, ?_⟩
  intro hx
  have hh : ((nbrs w i).erase j).filter (fun k => 0 ≤ xval M i k) =
      (nbrs w i).filter (fun k => 0 ≤ xval M i k) := by
    ext k
    by_cases h : k = j
    · simp [h,hx.not_ge]
    simp [h]
  rw [hh]; exact h1

end QTriBounds

open QMCTriFree.Circuit
open scoped Real
namespace QTriBounds
variable {β x p q : ℝ}
lemma p_sqrt (hb : 0 ≤ β) (hb' : β ≤ 1) :
    Real.sqrt (1-β^2)^2 = 1-β^2 ∧ Real.sqrt (1-β^2) ≤ 1 := by
  have hh : 0 ≤ 1-β^2 := by nlinarith
  exact ⟨Real.sq_sqrt hh, Real.sqrt_le_iff.mpr ⟨by norm_num, by nlinarith⟩⟩

lemma chord (hb : 0 ≤ β) (hb' : β ≤ 1) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    Real.sqrt (1-β^2) + (1-Real.sqrt (1-β^2))*x ≤ Real.sqrt (1-β^2*(1-x)^2) := by
  obtain ⟨hs,hs'⟩ := p_sqrt hb hb'
  have hz := mul_nonneg (mul_nonneg (sub_nonneg.mpr hs') hx) (sub_nonneg.mpr hx')
  have ht : (Real.sqrt (1-β^2) + (1-Real.sqrt (1-β^2))*x)^2 ≤ 1-β^2*(1-x)^2 := by
    linear_combination (1-x)^2 * hs + 2 * hz
  exact Real.le_sqrt_of_sq_le ht

lemma bracket_hi (hb : 0 ≤ β) (hb' : β ≤ 1) (hx : 0 ≤ x) (hx' : x ≤ 1)
    (hp : Real.sqrt (1-β^2*(1-x)^2) ≤ p) (hq : Real.sqrt (1-β^2*(1-x)^2) ≤ q) :
    bracket β x ≤ 1/2 + 1/2*p*q + 1/π * (β*x) * (p+q) := by
  have h1 := mul_le_mul hp hq (Real.sqrt_nonneg _) ((Real.sqrt_nonneg _).trans hp)
  have hb2 : β^2 ≤ 1 := by nlinarith
  have hx2 : (1-x)^2 ≤ 1 := by nlinarith
  rw [Real.mul_self_sqrt (sub_nonneg.mpr (mul_le_one₀ hb2 (sq_nonneg _) hx2))] at h1
  have h2 := add_le_add ((chord hb hb' hx hx').trans hp) ((chord hb hb' hx hx').trans hq)
  have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 1/π*(β*x))
  unfold bracket
  linear_combination h1 / 2 + h3

lemma bracket_lo (hb : 0 ≤ β) (hb' : β ≤ 1) (hx : -1 ≤ x) (hx' : x < 0)
    (hp : Real.sqrt (1-β^2) ≤ p) (hq : Real.sqrt (1-β^2) ≤ q) :
    bracket β x ≤ 1/2 + 1/2*p*q := by
  obtain ⟨hs,hs'⟩ := p_sqrt hb hb'
  let a := Real.sqrt (1-β^2)
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have h1 := mul_le_mul hp hq ha (ha.trans hp)
  rw [← sq, hs] at h1
  have h2 : 1-a ≤ β^2 := by unfold a at *; nlinarith
  have hc : 2/π*β ≤ 1 :=
    mul_le_one₀ ((div_le_one Real.pi_pos).mpr (by linarith [Real.pi_gt_three])) hb hb'
  have hx2 : 2/π*β*x*a ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by positivity) hx'.le) ha
  have hx3 : 2/π*β*(1-a)*x^2 ≤ β^2*x^2 := by
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    exact (mul_le_of_le_one_left (sub_nonneg.mpr hs') hc).trans h2
  have hx4 := mul_nonneg (sq_nonneg β) (show 0 ≤ -x-x^2/2 by nlinarith)
  unfold a at *
  unfold bracket
  linarith

end QTriBounds

open Matrix QMCTriFree.Circuit QTriBounds

theorem solution {n : ℕ} (w : Fin n → Fin n → ℝ) (hw : IsWeightedGraph w)
    (htf : IsTriangleFree w) (M : Matrix (P2 n) (P2 n) ℝ) (hM : IsFeasible M)
    (β : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (v : Fin n → Fin 3 → ℝ) (hv : ∀ k, v k ⬝ᵥ v k = 1)
    (i j : Fin n) (hij : i ≠ j) (hwij : w i j ≠ 0) :
    Eij v i j * bracket β (xval M i j) ≤ avgEdgeEnergy w (thetaOf β M) v i j := by
  apply le_trans _ (lemma_12 w hw htf _ (theta_symm β M) v hv i j hij hwij)
  apply mul_le_mul_of_nonneg_left _ (E_pos v hv i j)
  obtain ⟨hl,hu⟩ := x_bounds hM hij hwij
  obtain ⟨hp,hp'⟩ := nb_bound hw hM hβ0 hβ1 hij hwij
  have hji : w j i ≠ 0 := by rw [hw.1]; exact hwij
  have hh := nb_bound hw hM hβ0 hβ1 hij.symm hji
  rw [x_symm M j i] at hh
  have he : (∏ l ∈ (nbrs w j).erase i, Real.cos (2*thetaOf β M l j)) = nb w M β j i :=
    Finset.prod_congr rfl (fun l _ => by rw [theta_symm β M l j])
  rw [he]
  change _ ≤ 1/2 + 1/2*nb w M β i j*nb w M β j i +
    1/Real.pi * Real.sin (2*thetaOf β M i j) * (nb w M β i j + nb w M β j i)
  rcases le_or_gt 0 (xval M i j) with hx|hx
  · rw [thetaOf, if_pos hx, ← mul_assoc (2:ℝ), show (2:ℝ)*(1/2) = 1 by norm_num,
      one_mul, Real.sin_arcsin (by nlinarith : -1 ≤ β*xval M i j)
      (mul_le_one₀ hβ1 hx hu)]
    exact bracket_hi hβ0 hβ1 hx hu hp hh.1
  rw [thetaOf, if_neg hx.not_ge, mul_zero, Real.sin_zero, mul_zero, zero_mul, add_zero]
  exact bracket_lo hβ0 hβ1 hl hx (hp' hx) (hh.2 hx)
