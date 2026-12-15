-- Prove2me | solution 1 for ShorEBAdditivity.eq_4
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T04:52:17.84161+00:00
-- url     : https://prove2.me/submissions/f5d23e51-9254-4b5d-82c3-355752945b29

import Mathlib
import Definitions.hex_e7.hex_33.Def_QAlgorithms_Defs_Information
import Definitions.hex_0f.hex_8e.Def_QAlgorithms_Defs_Measurement
import Definitions.hex_7e.hex_36.Def_QAlgorithms_Defs_Channel
import Definitions.hex_f2.hex_89.Def_QAlgorithms_Defs_Ensemble
import Definitions.hex_17.hex_dd.Def_ShorEBAdditivity_tensorChannel
import Definitions.hex_d4.hex_26.Def_ShorEBAdditivity_holevoCapacity

open Matrix
open scoped Kronecker ComplexOrder

namespace ShorAux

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
    QAlgorithms.vnEntropy A * Real.log 2 = ∑ i, Real.negMulLog (hH.eigenvalues i) := by
  unfold QAlgorithms.vnEntropy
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
    QAlgorithms.vnEntropy A * Real.log 2 = ∑ i, Real.negMulLog (d i) := by
  have hH : A.IsHermitian := by
    rw [hA]
    unfold IsHermitian
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, diagonal_conjTranspose,
      ← mul_assoc]
    congr 3
    ext i
    simp
  rw [vn_mul_log A hH, sum_eig_eq A U hU d hA hH]


lemma unitary_row {n : Type*} [Fintype n] [DecidableEq n] (W : Matrix n n ℂ)
    (hW : W ∈ Matrix.unitaryGroup n ℂ) (k : n) : ∑ l, Complex.normSq (W k l) = 1 := by
  have h := congrFun (congrFun ((Matrix.mem_unitaryGroup_iff).1 hW) k) k
  simp only [mul_apply, star_apply, one_apply_eq] at h
  have : ∑ l, ((Complex.normSq (W k l) : ℝ) : ℂ) = 1 := by
    rw [← h]; refine Finset.sum_congr rfl fun l _ => ?_
    rw [Complex.star_def, Complex.mul_conj]
  exact_mod_cast this

lemma unitary_col {n : Type*} [Fintype n] [DecidableEq n] (W : Matrix n n ℂ)
    (hW : W ∈ Matrix.unitaryGroup n ℂ) (l : n) : ∑ k, Complex.normSq (W k l) = 1 := by
  have h := congrFun (congrFun ((Matrix.mem_unitaryGroup_iff').1 hW) l) l
  simp only [mul_apply, star_apply, one_apply_eq] at h
  have : ∑ k, ((Complex.normSq (W k l) : ℝ) : ℂ) = 1 := by
    rw [← h]; refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_comm, Complex.star_def, Complex.mul_conj]
  exact_mod_cast this

lemma diag_conj_re {n : Type*} [Fintype n] [DecidableEq n] (W : Matrix n n ℂ) (d : n → ℝ) (k : n) :
    ((W * diagonal (fun i => (d i : ℂ)) * Wᴴ) k k).re = ∑ l, Complex.normSq (W k l) * d l := by
  simp only [mul_apply, diagonal_apply, conjTranspose_apply, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, Complex.re_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [mul_comm (W k l), mul_assoc, Complex.star_def, Complex.mul_conj]
  simp [mul_comm]

lemma peierls_aux {n : Type*} [Fintype n] [DecidableEq n] (B U V : Matrix n n ℂ)
    (hU : U ∈ Matrix.unitaryGroup n ℂ) (hV : V ∈ Matrix.unitaryGroup n ℂ) (lam : n → ℝ)
    (hl : ∀ l, 0 ≤ lam l) (hBd : B = U * diagonal (fun i => ((lam i : ℝ) : ℂ)) * Uᴴ) :
    ∑ l, Real.negMulLog (lam l) ≤ ∑ k, Real.negMulLog ((Vᴴ * B * V) k k).re := by
  set W := Vᴴ * U
  have hW : W ∈ Matrix.unitaryGroup n ℂ := by
    refine Submonoid.mul_mem _ ?_ hU
    have : Vᴴ = star V := rfl
    rw [this]; exact Unitary.star_mem hV
  have hc : ∀ k, ((Vᴴ * B * V) k k).re = ∑ l, Complex.normSq (W k l) * lam l := by
    intro k
    rw [← diag_conj_re]
    congr 2
    rw [hBd]
    simp only [W, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
  simp_rw [hc]
  have hj : ∀ k, ∑ l, Complex.normSq (W k l) * Real.negMulLog (lam l)
      ≤ Real.negMulLog (∑ l, Complex.normSq (W k l) * lam l) := by
    intro k
    have := Real.concaveOn_negMulLog.le_map_sum (t := Finset.univ)
      (w := fun l => Complex.normSq (W k l)) (p := fun l => lam l)
      (fun l _ => Complex.normSq_nonneg _) (unitary_row W hW k)
      (fun l _ => Set.mem_Ici.2 (hl l))
    simpa [smul_eq_mul] using this
  calc ∑ l, Real.negMulLog (lam l)
      = ∑ k, ∑ l, Complex.normSq (W k l) * Real.negMulLog (lam l) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [← Finset.sum_mul, unitary_col W hW l, one_mul]
    _ ≤ _ := Finset.sum_le_sum fun k _ => hj k

lemma peierls {n : Type*} [Fintype n] [DecidableEq n] (B : Matrix n n ℂ) (hB : B.PosSemidef)
    (V : Matrix n n ℂ) (hV : V ∈ Matrix.unitaryGroup n ℂ) :
    ∑ l, Real.negMulLog (hB.1.eigenvalues l) ≤ ∑ k, Real.negMulLog ((Vᴴ * B * V) k k).re :=
  peierls_aux B _ V (hB.1.eigenvectorUnitary).2 hV _ (hB.eigenvalues_nonneg)
    hB.1.spectral_theorem

lemma vn_concave {n ι : Type*} [Fintype n] [DecidableEq n] [Fintype ι] (w : ι → ℝ)
    (hw0 : ∀ j, 0 ≤ w j) (hw1 : ∑ j, w j = 1) (A : ι → Matrix n n ℂ)
    (hA : ∀ j, (A j).PosSemidef) :
    ∑ j, w j * QAlgorithms.vnEntropy (A j) ≤
      QAlgorithms.vnEntropy (∑ j, ((w j : ℝ) : ℂ) • A j) := by
  set M := ∑ j, ((w j : ℝ) : ℂ) • A j
  have hM : M.PosSemidef := by
    apply Matrix.posSemidef_sum
    intro j _
    exact (hA j).smul (Complex.zero_le_real.2 (hw0 j))
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [← mul_le_mul_iff_of_pos_right hl, vn_mul_log M hM.1, Finset.sum_mul]
  simp_rw [mul_assoc, vn_mul_log _ (hA _).1]
  set V : Matrix n n ℂ := (hM.1.eigenvectorUnitary : Matrix n n ℂ)
  have hV : V ∈ Matrix.unitaryGroup n ℂ := (hM.1.eigenvectorUnitary).2
  have hD : Vᴴ * M * V = diagonal (fun i => ((hM.1.eigenvalues i : ℝ) : ℂ)) := by
    have := hM.1.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_star_apply] at this
    exact this
  have hx : ∀ k, hM.1.eigenvalues k = ∑ j, w j * ((Vᴴ * A j * V) k k).re := by
    intro k
    have h1 := congrFun (congrFun hD k) k
    rw [diagonal_apply_eq] at h1
    have h2 : (Vᴴ * M * V) k k = ∑ j, ((w j : ℝ) : ℂ) * (Vᴴ * A j * V) k k := by
      simp only [M, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    rw [h2] at h1
    have h3 := congrArg Complex.re h1
    rw [Complex.re_sum] at h3
    simp only [Complex.ofReal_re] at h3
    rw [← h3]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp
  have hpos : ∀ j k, 0 ≤ ((Vᴴ * A j * V) k k).re := by
    intro j k
    have := ((hA j).conjTranspose_mul_mul_same V).diag_nonneg (i := k)
    have h' : Vᴴ * A j * V = Vᴴ * A j * V := rfl
    exact (Complex.nonneg_iff.1 this).1
  calc ∑ j, w j * ∑ l, Real.negMulLog ((hA j).1.eigenvalues l)
      ≤ ∑ j, w j * ∑ k, Real.negMulLog ((Vᴴ * A j * V) k k).re := by
        refine Finset.sum_le_sum fun j _ => ?_
        exact mul_le_mul_of_nonneg_left (peierls (A j) (hA j) V hV) (hw0 j)
    _ = ∑ k, ∑ j, w j * Real.negMulLog ((Vᴴ * A j * V) k k).re := by
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    _ ≤ ∑ k, Real.negMulLog (hM.1.eigenvalues k) := by
        refine Finset.sum_le_sum fun k _ => ?_
        rw [hx k]
        have := Real.concaveOn_negMulLog.le_map_sum (t := Finset.univ)
          (w := w) (p := fun j => ((Vᴴ * A j * V) k k).re)
          (fun j _ => hw0 j) hw1 (fun j _ => Set.mem_Ici.2 (hpos j k))
        simpa [smul_eq_mul] using this


lemma vn_submatrix {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (X : Matrix m m ℂ) (hX : X.IsHermitian) (e : n ≃ m) :
    QAlgorithms.vnEntropy (X.submatrix e e) * Real.log 2 =
      QAlgorithms.vnEntropy X * Real.log 2 := by
  set U : Matrix m m ℂ := (hX.eigenvectorUnitary : Matrix m m ℂ)
  have hU : U ∈ Matrix.unitaryGroup m ℂ := (hX.eigenvectorUnitary).2
  have hXd : X = U * diagonal (fun i => ((hX.eigenvalues i : ℝ) : ℂ)) * Uᴴ :=
    hX.spectral_theorem
  rw [vn_mul_log X hX]
  have hU' : U.submatrix e e ∈ Matrix.unitaryGroup n ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    have h1 : star (U.submatrix e e) = (star U).submatrix e e := by
      simp [Matrix.star_eq_conjTranspose, conjTranspose_submatrix]
    rw [h1, submatrix_mul_equiv, (Matrix.mem_unitaryGroup_iff).1 hU, submatrix_one_equiv]
  rw [vn_decomp (X.submatrix e e) (U.submatrix e e) hU' (fun i => hX.eigenvalues (e i))]
  · exact Equiv.sum_comp e (fun i => Real.negMulLog (hX.eigenvalues i))
  · conv_lhs => rw [hXd]
    rw [← submatrix_mul_equiv (e₂ := e), ← submatrix_mul_equiv (e₂ := e), submatrix_diagonal_equiv,
      conjTranspose_submatrix]
    rfl

lemma vn_blockDiagonal {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]
    (C : ι → Matrix α α ℂ) (hC : ∀ i, (C i).IsHermitian) :
    QAlgorithms.vnEntropy (blockDiagonal C) * Real.log 2 =
      ∑ i, QAlgorithms.vnEntropy (C i) * Real.log 2 := by
  set U : ι → Matrix α α ℂ := fun i => ((hC i).eigenvectorUnitary : Matrix α α ℂ)
  have hU : ∀ i, U i ∈ Matrix.unitaryGroup α ℂ := fun i => ((hC i).eigenvectorUnitary).2
  have hUb : blockDiagonal U ∈ Matrix.unitaryGroup (α × ι) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    rw [Matrix.star_eq_conjTranspose, blockDiagonal_conjTranspose, ← blockDiagonal_mul]
    have : (fun k => U k * (U k)ᴴ) = 1 := by
      funext k
      exact (Matrix.mem_unitaryGroup_iff).1 (hU k)
    rw [this, blockDiagonal_one]
  rw [vn_decomp (blockDiagonal C) (blockDiagonal U) hUb
    (fun ik => (hC ik.2).eigenvalues ik.1)]
  · rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [vn_mul_log (C i) (hC i)]
  · have : C = fun i => U i * diagonal (fun x => (((hC i).eigenvalues x : ℝ) : ℂ)) * (U i)ᴴ := by
      funext i
      exact (hC i).spectral_theorem
    conv_lhs => rw [this]
    rw [blockDiagonal_mul, blockDiagonal_mul, ← blockDiagonal_conjTranspose,
      blockDiagonal_diagonal]

lemma vn_smul {α : Type*} [Fintype α] [DecidableEq α] (c : ℝ) (B : Matrix α α ℂ)
    (hB : B.IsHermitian) :
    QAlgorithms.vnEntropy (((c : ℝ) : ℂ) • B) * Real.log 2 =
      Real.negMulLog c * (B.trace).re + c * (QAlgorithms.vnEntropy B * Real.log 2) := by
  set U : Matrix α α ℂ := (hB.eigenvectorUnitary : Matrix α α ℂ)
  have hU : U ∈ Matrix.unitaryGroup α ℂ := (hB.eigenvectorUnitary).2
  have hBd : B = U * diagonal (fun i => ((hB.eigenvalues i : ℝ) : ℂ)) * Uᴴ := hB.spectral_theorem
  rw [vn_decomp _ U hU (fun x => c * hB.eigenvalues x), vn_mul_log B hB]
  · rw [hB.trace_eq_sum_eigenvalues, Complex.re_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Real.negMulLog_mul]
    have : (((hB.eigenvalues x : ℝ) : ℂ)).re = hB.eigenvalues x := Complex.ofReal_re _
    erw [this]
    ring
  · conv_lhs => rw [hBd]
    rw [← Matrix.smul_mul, ← Matrix.mul_smul]
    congr 2
    ext i j
    simp [diagonal_apply]

lemma vn_diagonal {α : Type*} [Fintype α] [DecidableEq α] (d : α → ℝ) :
    QAlgorithms.vnEntropy (diagonal fun i => ((d i : ℝ) : ℂ)) * Real.log 2 =
      ∑ i, Real.negMulLog (d i) :=
  vn_decomp _ 1 (Submonoid.one_mem _) d (by simp)

lemma traceRight_eq_sum {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (M : Matrix (α × β) (α × β) ℂ) :
    QAlgorithms.traceRight M = ∑ h : β,
      (Matrix.of fun (r : α × β) (a : α) => if r = (a, h) then (1 : ℂ) else 0)ᴴ * M *
      (Matrix.of fun (r : α × β) (a : α) => if r = (a, h) then (1 : ℂ) else 0) := by
  ext j k
  simp only [QAlgorithms.traceRight, Matrix.of_apply, Matrix.sum_apply, mul_apply,
    conjTranspose_apply]
  refine Finset.sum_congr rfl fun h _ => ?_
  simp [apply_ite, ite_mul]

lemma traceLeft_eq_sum {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (M : Matrix (α × β) (α × β) ℂ) :
    QAlgorithms.traceLeft M = ∑ h : α,
      (Matrix.of fun (r : α × β) (b : β) => if r = (h, b) then (1 : ℂ) else 0)ᴴ * M *
      (Matrix.of fun (r : α × β) (b : β) => if r = (h, b) then (1 : ℂ) else 0) := by
  ext j k
  simp only [QAlgorithms.traceLeft, Matrix.of_apply, Matrix.sum_apply, mul_apply,
    conjTranspose_apply]
  refine Finset.sum_congr rfl fun h _ => ?_
  simp [apply_ite, ite_mul]

lemma traceRight_psd {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (M : Matrix (α × β) (α × β) ℂ) (hM : M.PosSemidef) :
    (QAlgorithms.traceRight M).PosSemidef := by
  rw [traceRight_eq_sum]
  exact Matrix.posSemidef_sum _ fun h _ => hM.conjTranspose_mul_mul_same _

lemma traceLeft_psd {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (M : Matrix (α × β) (α × β) ℂ) (hM : M.PosSemidef) :
    (QAlgorithms.traceLeft M).PosSemidef := by
  rw [traceLeft_eq_sum]
  exact Matrix.posSemidef_sum _ fun h _ => hM.conjTranspose_mul_mul_same _

lemma trace_traceRight {α β : Type*} [Fintype α] [Fintype β]
    (M : Matrix (α × β) (α × β) ℂ) : (QAlgorithms.traceRight M).trace = M.trace := by
  simp [QAlgorithms.traceRight, Matrix.trace, Fintype.sum_prod_type]

lemma trace_traceLeft {α β : Type*} [Fintype α] [Fintype β]
    (M : Matrix (α × β) (α × β) ℂ) : (QAlgorithms.traceLeft M).trace = M.trace := by
  simp [QAlgorithms.traceLeft, Matrix.trace, Fintype.sum_prod_type]
  exact Finset.sum_comm


set_option linter.unusedSectionVars false

lemma vn_kron {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (X : Matrix α α ℂ) (Y : Matrix β β ℂ) (hX : X.IsHermitian) (hY : Y.IsHermitian) :
    QAlgorithms.vnEntropy (X ⊗ₖ Y) * Real.log 2 =
      (Y.trace).re * (QAlgorithms.vnEntropy X * Real.log 2) +
        (X.trace).re * (QAlgorithms.vnEntropy Y * Real.log 2) := by
  set U : Matrix α α ℂ := (hX.eigenvectorUnitary : Matrix α α ℂ)
  set V : Matrix β β ℂ := (hY.eigenvectorUnitary : Matrix β β ℂ)
  have hU : U ∈ Matrix.unitaryGroup α ℂ := (hX.eigenvectorUnitary).2
  have hV : V ∈ Matrix.unitaryGroup β ℂ := (hY.eigenvectorUnitary).2
  have hUV : U ⊗ₖ V ∈ Matrix.unitaryGroup (α × β) ℂ := Matrix.kronecker_mem_unitary hU hV
  have hXd : X = U * diagonal (fun i => ((hX.eigenvalues i : ℝ) : ℂ)) * Uᴴ := hX.spectral_theorem
  have hYd : Y = V * diagonal (fun i => ((hY.eigenvalues i : ℝ) : ℂ)) * Vᴴ := hY.spectral_theorem
  have tX : (X.trace).re = ∑ i, hX.eigenvalues i := by
    rw [hX.trace_eq_sum_eigenvalues]; simp [Complex.re_sum]
  have tY : (Y.trace).re = ∑ i, hY.eigenvalues i := by
    rw [hY.trace_eq_sum_eigenvalues]; simp [Complex.re_sum]
  rw [vn_decomp (X ⊗ₖ Y) (U ⊗ₖ V) hUV (fun ik => hX.eigenvalues ik.1 * hY.eigenvalues ik.2),
    vn_mul_log X hX, vn_mul_log Y hY, tX, tY]
  · rw [Fintype.sum_prod_type]
    simp only [Real.negMulLog_mul, Finset.sum_add_distrib]
    have e1 : ∑ i, ∑ k, hY.eigenvalues k * Real.negMulLog (hX.eigenvalues i) =
        (∑ k, hY.eigenvalues k) * ∑ i, Real.negMulLog (hX.eigenvalues i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_; rw [Finset.sum_mul]
    have e2 : ∑ i, ∑ k, hX.eigenvalues i * Real.negMulLog (hY.eigenvalues k) =
        (∑ i, hX.eigenvalues i) * ∑ k, Real.negMulLog (hY.eigenvalues k) := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => ?_; rw [Finset.mul_sum]
    rw [e1, e2]
  · conv_lhs => rw [hXd, hYd]
    rw [mul_kronecker_mul, mul_kronecker_mul, diagonal_kronecker_diagonal,
      conjTranspose_kronecker]
    congr 2
    ext ik
    push_cast; rfl

lemma vn_single {ι : Type*} [Fintype ι] [DecidableEq ι] (j : ι) :
    QAlgorithms.vnEntropy (Matrix.single j j (1 : ℂ)) = 0 := by
  have h : Matrix.single j j (1 : ℂ) =
      diagonal (fun i => (((if i = j then 1 else 0 : ℝ)) : ℂ)) := by
    ext a b
    simp only [Matrix.single_apply, Matrix.diagonal_apply]
    by_cases ha : a = j <;> by_cases hb : b = j <;> by_cases hab : a = b <;> simp_all [eq_comm]
  have := vn_diagonal (fun i => (if i = j then 1 else 0 : ℝ))
  rw [← h] at this
  have h2 : ∑ i, Real.negMulLog (if i = j then (1 : ℝ) else 0) = 0 :=
    Finset.sum_eq_zero fun i _ => by split_ifs <;> simp
  rw [h2] at this
  exact (mul_eq_zero.1 this).resolve_right (Real.log_pos (by norm_num)).ne'

lemma single_herm {ι : Type*} [DecidableEq ι] (j : ι) :
    (Matrix.single j j (1 : ℂ)).IsHermitian := by
  ext a b
  simp only [conjTranspose_apply, Matrix.single_apply]
  by_cases ha : a = j <;> by_cases hb : b = j <;> simp_all [eq_comm]

lemma chan_expand {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (Ψ : QAlgorithms.Superop ι κ) (hΨ : QAlgorithms.IsChannel Ψ) (X : Matrix ι ι ℂ) :
    Ψ X = ∑ i, ∑ j, X i j • Ψ (Matrix.single i j 1) := by
  obtain ⟨m, E, -, hE⟩ := hΨ
  simp only [hE, QAlgorithms.krausApply]
  conv_lhs => rw [Matrix.matrix_eq_sum_single X]
  simp only [Matrix.mul_sum, Matrix.sum_mul, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [show Matrix.single k i (X k i) = X k i • Matrix.single k i (1 : ℂ) by
    rw [Matrix.smul_single, smul_eq_mul, mul_one]]
  rw [Matrix.mul_smul, Matrix.smul_mul]

lemma chan_psd {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (Ψ : QAlgorithms.Superop ι κ) (hΨ : QAlgorithms.IsChannel Ψ) (X : Matrix ι ι ℂ)
    (hX : X.PosSemidef) : (Ψ X).PosSemidef := by
  obtain ⟨m, E, -, hE⟩ := hΨ
  rw [hE, QAlgorithms.krausApply]
  exact Matrix.posSemidef_sum _ fun j _ => hX.mul_mul_conjTranspose_same _

lemma chan_trace {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (Ψ : QAlgorithms.Superop ι κ) (hΨ : QAlgorithms.IsChannel Ψ) (X : Matrix ι ι ℂ) :
    (Ψ X).trace = X.trace := by
  obtain ⟨m, E, hK, hE⟩ := hΨ
  rw [hE, QAlgorithms.krausApply, Matrix.trace_sum]
  have : ∀ j, (E j * X * (E j)ᴴ).trace = ((E j)ᴴ * E j * X).trace := fun j => by
    rw [Matrix.trace_mul_cycle]
  simp_rw [this, ← Matrix.trace_sum, ← Finset.sum_mul]
  rw [hK, Matrix.one_mul]

lemma tensorChannel_kron {A A' B B' : Type*} [Fintype A] [DecidableEq A] [Fintype A']
    [Fintype B] [DecidableEq B] [Fintype B']
    (Ψ : QAlgorithms.Superop A A') (Φ : QAlgorithms.Superop B B') (hΨ : QAlgorithms.IsChannel Ψ)
    (hΦ : QAlgorithms.IsChannel Φ) (X : Matrix A A ℂ) (Y : Matrix B B ℂ) :
    ShorEBAdditivity.tensorChannel Ψ Φ (X ⊗ₖ Y) = Ψ X ⊗ₖ Φ Y := by
  have h1 := chan_expand Ψ hΨ X
  have h2 := chan_expand Φ hΦ Y
  ext x y
  rw [h1, h2]
  simp only [ShorEBAdditivity.tensorChannel, Matrix.kroneckerMap_apply, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul]
  simp_rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring

lemma dens_sum {A : Type*} [Fintype A] {n : ℕ} (p : Fin n → ℝ) (ρ : Fin n → Matrix A A ℂ)
    (h : ShorEBAdditivity.IsEnsemble p ρ) :
    QAlgorithms.IsDensityMatrix (∑ i, (p i : ℂ) • ρ i) := by
  refine ⟨Matrix.posSemidef_sum _ fun i _ => (h.2.2 i).1.smul
    (Complex.zero_le_real.2 (h.1 i)), ?_⟩
  rw [Matrix.trace_sum]
  simp only [Matrix.trace_smul, (h.2.2 _).2, smul_eq_mul, mul_one]
  rw [← Complex.ofReal_sum, h.2.1, Complex.ofReal_one]

lemma vn_kron_dens {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (X : Matrix α α ℂ) (Y : Matrix β β ℂ) (hX : QAlgorithms.IsDensityMatrix X)
    (hY : QAlgorithms.IsDensityMatrix Y) :
    QAlgorithms.vnEntropy (X ⊗ₖ Y) = QAlgorithms.vnEntropy X + QAlgorithms.vnEntropy Y := by
  have hL : 0 < Real.log 2 := Real.log_pos (by norm_num)
  apply mul_right_cancel₀ hL.ne'
  rw [vn_kron X Y hX.1.1 hY.1.1, hX.2, hY.2]
  simp; ring

lemma chan_dens {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (Ψ : QAlgorithms.Superop ι κ) (hΨ : QAlgorithms.IsChannel Ψ) (X : Matrix ι ι ℂ)
    (hX : QAlgorithms.IsDensityMatrix X) : QAlgorithms.IsDensityMatrix (Ψ X) :=
  ⟨chan_psd Ψ hΨ X hX.1, by rw [chan_trace Ψ hΨ, hX.2]⟩

end ShorAux

open ShorAux QAlgorithms ShorEBAdditivity in
theorem solution {A A' B B' : Type*} [Fintype A] [DecidableEq A] [Fintype A'] [DecidableEq A']
    [Fintype B] [DecidableEq B] [Fintype B'] [DecidableEq B']
    (Ψ : Superop A A') (Φ : Superop B B') (hΨ : IsChannel Ψ) (hΦ : IsChannel Φ) :
    holevoCapacity Ψ + holevoCapacity Φ ≤ holevoCapacity (tensorChannel Ψ Φ) := by
  -- product ensembles
  have key : ∀ (n : ℕ) (p : Fin n → ℝ) (ρ : Fin n → Matrix A A ℂ), IsEnsemble p ρ →
      ∀ (n' : ℕ) (p' : Fin n' → ℝ) (ρ' : Fin n' → Matrix B B ℂ), IsEnsemble p' ρ' →
      ((holevoChi Ψ p ρ + holevoChi Φ p' ρ' : ℝ) : EReal) ≤ holevoCapacity (tensorChannel Ψ Φ) := by
    intro n p ρ hp n' p' ρ' hp'
    set e := (finProdFinEquiv : Fin n × Fin n' ≃ Fin (n * n'))
    set P : Fin (n * n') → ℝ := fun k => p (e.symm k).1 * p' (e.symm k).2
    set R : Fin (n * n') → Matrix (A × B) (A × B) ℂ := fun k => ρ (e.symm k).1 ⊗ₖ ρ' (e.symm k).2
    have hsum : ∀ g : Fin n × Fin n' → ℝ, ∑ k, g (e.symm k) = ∑ i, ∑ j, g (i, j) := fun g => by
      rw [e.symm.sum_comp g, Fintype.sum_prod_type]
    have hsumM : ∀ g : Fin n × Fin n' → Matrix (A × B) (A × B) ℂ,
        ∑ k, g (e.symm k) = ∑ i, ∑ j, g (i, j) := fun g => by
      rw [e.symm.sum_comp g, Fintype.sum_prod_type]
    have hens : IsEnsemble P R := by
      refine ⟨fun k => mul_nonneg (hp.1 _) (hp'.1 _), ?_, fun k => ?_⟩
      · rw [hsum (fun ij => p ij.1 * p' ij.2)]
        simp only [← Finset.mul_sum, ← Finset.sum_mul, hp.2.1, hp'.2.1, one_mul]
      · refine ⟨(hp.2.2 _).1.kronecker (hp'.2.2 _).1, ?_⟩
        rw [Matrix.trace_kronecker, (hp.2.2 _).2, (hp'.2.2 _).2, one_mul]
    have havg : ∑ k, (P k : ℂ) • R k = (∑ i, (p i : ℂ) • ρ i) ⊗ₖ (∑ j, (p' j : ℂ) • ρ' j) := by
      rw [hsumM (fun ij => ((p ij.1 * p' ij.2 : ℝ) : ℂ) • (ρ ij.1 ⊗ₖ ρ' ij.2))]
      ext x y
      simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply, smul_eq_mul,
        Finset.sum_mul, Finset.mul_sum]
      conv_rhs => rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by push_cast; ring
    have hχ : holevoChi (tensorChannel Ψ Φ) P R = holevoChi Ψ p ρ + holevoChi Φ p' ρ' := by
      simp only [holevoChi]
      rw [havg, tensorChannel_kron Ψ Φ hΨ hΦ,
        vn_kron_dens _ _ (chan_dens Ψ hΨ _ (dens_sum p ρ hp))
          (chan_dens Φ hΦ _ (dens_sum p' ρ' hp'))]
      rw [hsum (fun ij => p ij.1 * p' ij.2 * vnEntropy (tensorChannel Ψ Φ (ρ ij.1 ⊗ₖ ρ' ij.2)))]
      simp only [tensorChannel_kron Ψ Φ hΨ hΦ]
      simp only [vn_kron_dens _ _ (chan_dens Ψ hΨ _ (hp.2.2 _)) (chan_dens Φ hΦ _ (hp'.2.2 _)),
        mul_add, Finset.sum_add_distrib]
      have e1 : ∑ i, ∑ j, p i * p' j * vnEntropy (Ψ (ρ i)) = ∑ i, p i * vnEntropy (Ψ (ρ i)) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_mul, ← Finset.mul_sum, hp'.2.1]; ring
      have e2 : ∑ i, ∑ j, p i * p' j * vnEntropy (Φ (ρ' j)) =
          ∑ j, p' j * vnEntropy (Φ (ρ' j)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Finset.sum_mul, ← Finset.sum_mul, hp.2.1]; ring
      rw [e1, e2]; ring
    rw [← hχ]
    exact le_iSup_of_le (n * n') (le_iSup_of_le P (le_iSup_of_le R (le_iSup_of_le hens le_rfl)))
  apply EReal.add_le_of_forall_lt
  intro x hx y hy
  simp only [holevoCapacity, lt_iSup_iff] at hx hy
  obtain ⟨n, p, ρ, hp, hx⟩ := hx
  obtain ⟨n', p', ρ', hp', hy⟩ := hy
  calc x + y ≤ ((holevoChi Ψ p ρ : ℝ) : EReal) + ((holevoChi Φ p' ρ' : ℝ) : EReal) :=
        add_le_add hx.le hy.le
    _ = ((holevoChi Ψ p ρ + holevoChi Φ p' ρ' : ℝ) : EReal) := by rw [EReal.coe_add]
    _ ≤ _ := key n p ρ hp n' p' ρ' hp'
