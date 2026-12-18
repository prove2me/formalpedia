-- Prove2me | solution 1 for OptLindbladSim.remark_8_2
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T22:37:34.913726+00:00
-- url     : https://prove2.me/submissions/a5c76edc-a867-4403-a294-ab9f10e93954

import Definitions.hex_9d.hex_0d.Def_OptLindbladSim_TimeDependent
import Theorems.hex_c2.hex_a8.Thm_BenyOreshkov_AQEC_traceNorm_dual

set_option autoImplicit false
set_option synthInstance.maxSize 4096
open scoped Matrix ComplexConjugate Kronecker Matrix.Norms.L2Operator MatrixOrder ComplexOrder

open OptLindbladSim
open LindbladQueryOptimal.Simulation

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace R82Aux

open Matrix

lemma tn_eq {n : Type} [Fintype n] [DecidableEq n] (M : Matrix n n ℂ) :
    QAlgorithms.traceNorm M = WildeQIT.traceNorm M := by
  unfold QAlgorithms.traceNorm WildeQIT.traceNorm
  rw [CFC.sqrt_eq_real_sqrt (Mᴴ * M)
    (Matrix.nonneg_iff_posSemidef.mpr (Matrix.posSemidef_conjTranspose_mul_self M)), cfcₙ_eq_cfc]

lemma tn_nonneg {n : Type} [Fintype n] [DecidableEq n] (M : Matrix n n ℂ) :
    0 ≤ WildeQIT.traceNorm M := by
  obtain ⟨⟨⟨U, -, hU⟩, -⟩, -⟩ := BenyOreshkov.AQEC.traceNorm_dual M
  rw [hU]; exact norm_nonneg _

lemma op_contraction {n : Type} [Fintype n] [DecidableEq n] (M : Matrix n n ℂ) (h : ‖M‖ ≤ 1) :
    Mᴴ * M ≤ 1 := by
  rcases isEmpty_or_nonempty n with hn | hn
  · exact le_of_eq (Subsingleton.elim _ _)
  have h1 := CStarAlgebra.star_mul_le_algebraMap_norm_sq (a := M)
  have h2 : algebraMap ℝ (Matrix n n ℂ) (‖M‖ ^ 2) ≤ algebraMap ℝ (Matrix n n ℂ) 1 :=
    algebraMap_le_algebraMap.mpr (by nlinarith [norm_nonneg M])
  calc Mᴴ * M = star M * M := rfl
    _ ≤ algebraMap ℝ (Matrix n n ℂ) (‖M‖ ^ 2) := h1
    _ ≤ algebraMap ℝ (Matrix n n ℂ) 1 := h2
    _ = 1 := map_one _

lemma unitary_norm_le {n : Type} [Fintype n] [DecidableEq n] (U : Matrix n n ℂ)
    (hU : U ∈ Matrix.unitaryGroup n ℂ) : ‖U‖ ≤ 1 := by
  rcases isEmpty_or_nonempty n with hn | hn
  · have : U = 0 := Subsingleton.elim _ _
    rw [this, norm_zero]; exact zero_le_one
  · rw [CStarRing.norm_of_mem_unitary hU]

/-- Hölder's inequality `‖AYB‖₁ ≤ ‖A‖ ‖Y‖₁ ‖B‖`, from trace-norm duality. -/
lemma holder {n p : Type} [Fintype n] [DecidableEq n] [Fintype p] [DecidableEq p]
    (A : Matrix n p ℂ) (Y : Matrix p p ℂ) (B : Matrix p n ℂ) :
    WildeQIT.traceNorm (A * Y * B) ≤ ‖A‖ * ‖B‖ * WildeQIT.traceNorm Y := by
  obtain ⟨⟨⟨U, hU, hUeq⟩, -⟩, -⟩ := BenyOreshkov.AQEC.traceNorm_dual (A * Y * B)
  rw [hUeq]
  have htr : (A * Y * B * U).trace = (Y * (B * U * A)).trace := by
    rw [show A * Y * B * U = A * (Y * B * U) by simp only [Matrix.mul_assoc],
      Matrix.trace_mul_comm A, show Y * B * U * A = Y * (B * U * A) by simp only [Matrix.mul_assoc]]
  rw [htr]
  have hBUA : ‖B * U * A‖ ≤ ‖B‖ * ‖A‖ := by
    calc ‖B * U * A‖ ≤ ‖B * U‖ * ‖A‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ ‖B‖ * ‖U‖ * ‖A‖ := by
          gcongr; exact Matrix.l2_opNorm_mul _ _
      _ ≤ ‖B‖ * 1 * ‖A‖ := by gcongr; exact unitary_norm_le U hU
      _ = ‖B‖ * ‖A‖ := by ring
  by_cases hc : ‖A‖ * ‖B‖ = 0
  · have h0 : B * U * A = 0 := by
      rw [← norm_eq_zero]
      apply le_antisymm _ (norm_nonneg _)
      calc ‖B * U * A‖ ≤ ‖B‖ * ‖A‖ := hBUA
        _ = 0 := by rw [mul_comm]; exact hc
    rw [h0, Matrix.mul_zero, Matrix.trace_zero, norm_zero, hc, zero_mul]
  · have hcpos : 0 < ‖A‖ * ‖B‖ :=
      lt_of_le_of_ne (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (Ne.symm hc)
    set c := ‖A‖ * ‖B‖ with hcdef
    have hA' : ‖((c⁻¹ : ℝ) : ℂ) • (B * U * A)‖ ≤ 1 := by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_of_pos hcpos]
      rw [inv_mul_le_iff₀ hcpos, mul_one, hcdef, mul_comm ‖A‖]
      exact hBUA
    have key := (BenyOreshkov.AQEC.traceNorm_dual Y).2 _ (op_contraction _ hA')
    rw [Matrix.mul_smul, Matrix.trace_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_inv, abs_of_pos hcpos] at key
    rw [inv_mul_le_iff₀ hcpos] at key
    linarith [key]

lemma tn_add_le {n : Type} [Fintype n] [DecidableEq n] (X Y : Matrix n n ℂ) :
    WildeQIT.traceNorm (X + Y) ≤ WildeQIT.traceNorm X + WildeQIT.traceNorm Y := by
  obtain ⟨⟨⟨U, hU, hUeq⟩, -⟩, -⟩ := BenyOreshkov.AQEC.traceNorm_dual (X + Y)
  have hc : Uᴴ * U ≤ 1 := le_of_eq ((Matrix.mem_unitaryGroup_iff').mp hU)
  rw [hUeq, Matrix.add_mul, Matrix.trace_add]
  calc ‖(X * U).trace + (Y * U).trace‖ ≤ ‖(X * U).trace‖ + ‖(Y * U).trace‖ := norm_add_le _ _
    _ ≤ _ := add_le_add ((BenyOreshkov.AQEC.traceNorm_dual X).2 U hc)
        ((BenyOreshkov.AQEC.traceNorm_dual Y).2 U hc)

lemma tn_smul_le {n : Type} [Fintype n] [DecidableEq n] (c : ℂ) (X : Matrix n n ℂ) :
    WildeQIT.traceNorm (c • X) ≤ ‖c‖ * WildeQIT.traceNorm X := by
  obtain ⟨⟨⟨U, hU, hUeq⟩, -⟩, -⟩ := BenyOreshkov.AQEC.traceNorm_dual (c • X)
  have hc : Uᴴ * U ≤ 1 := le_of_eq ((Matrix.mem_unitaryGroup_iff').mp hU)
  rw [hUeq, Matrix.smul_mul, Matrix.trace_smul, norm_smul]
  exact mul_le_mul_of_nonneg_left ((BenyOreshkov.AQEC.traceNorm_dual X).2 U hc) (norm_nonneg _)

lemma tn_sub_le {n : Type} [Fintype n] [DecidableEq n] (X Y : Matrix n n ℂ) :
    WildeQIT.traceNorm (X - Y) ≤ WildeQIT.traceNorm X + WildeQIT.traceNorm Y := by
  rw [sub_eq_add_neg, ← neg_one_smul ℂ Y]
  calc WildeQIT.traceNorm (X + (-1 : ℂ) • Y) ≤ WildeQIT.traceNorm X +
      WildeQIT.traceNorm ((-1 : ℂ) • Y) := tn_add_le _ _
    _ ≤ WildeQIT.traceNorm X + ‖(-1 : ℂ)‖ * WildeQIT.traceNorm Y := by
        gcongr; exact tn_smul_le _ _
    _ = _ := by simp

/-- `‖1 ⊗ M‖ ≤ ‖M‖`. -/
lemma kron_norm_le {a p q : Type} [Fintype a] [DecidableEq a] [Fintype p] [DecidableEq p]
    [Fintype q] [DecidableEq q] (M : Matrix p q ℂ) : ‖(1 : Matrix a a ℂ) ⊗ₖ M‖ ≤ ‖M‖ := by
  rw [Matrix.l2_opNorm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro v
  set w := ((Matrix.toEuclideanLin (𝕜 := ℂ) (m := a × p) (n := a × q)).trans
    LinearMap.toContinuousLinearMap ((1 : Matrix a a ℂ) ⊗ₖ M)) v with hw
  have hcoord : ∀ r x, w (r, x) = ∑ y, M x y * v (r, y) := by
    intro r x
    simp only [hw, LinearEquiv.trans_apply, LinearMap.coe_toContinuousLinearMap']
    show ((1 : Matrix a a ℂ) ⊗ₖ M *ᵥ WithLp.ofLp v) (r, x) = _
    simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Matrix.one_apply,
      Fintype.sum_prod_type]
    rw [Finset.sum_eq_single r]
    · simp
    · intro r' _ hr'; simp [Ne.symm hr']
    · simp
  have hr : ∀ r : a, ∑ x, ‖w (r, x)‖ ^ 2 ≤ ‖M‖ ^ 2 * ∑ y, ‖v (r, y)‖ ^ 2 := by
    intro r
    have h1 := Matrix.l2_opNorm_mulVec M (WithLp.toLp 2 (fun y => v (r, y)))
    have hsq := pow_le_pow_left₀ (norm_nonneg _) h1 2
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at hsq
    have e1 : ∀ i, ((EuclideanSpace.equiv p ℂ).symm
        (M *ᵥ (WithLp.toLp 2 fun y => v (r, y)).ofLp)).ofLp i = ∑ y, M i y * v (r, y) :=
      fun i => rfl
    have e2 : ∀ i, (WithLp.toLp 2 fun y => v (r, y)).ofLp i = v (r, i) := fun i => rfl
    simp only [e1, e2] at hsq
    simp only [hcoord]
    exact hsq
  have hsq : ‖w‖ ^ 2 ≤ (‖M‖ * ‖v‖) ^ 2 := by
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type,
      Fintype.sum_prod_type, Finset.mul_sum]
    exact Finset.sum_le_sum (fun r _ => hr r)
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    two_ne_zero).mp hsq

/-- The partial trace over the middle factor. -/
def ptr {a l b : Type} [Fintype l] (Z : Matrix (a × (l × b)) (a × (l × b)) ℂ) :
    Matrix (a × b) (a × b) ℂ :=
  fun i j => ∑ k, Z (i.1, (k, i.2)) (j.1, (k, j.2))

/-- `U ⊗ I` on the middle factor. -/
def liftU {a l b : Type} [DecidableEq l] (U : Matrix (a × b) (a × b) ℂ) :
    Matrix (a × (l × b)) (a × (l × b)) ℂ :=
  Matrix.of fun i j => if i.2.1 = j.2.1 then U (i.1, i.2.2) (j.1, j.2.2) else 0

lemma liftU_unitary {a l b : Type} [Fintype a] [DecidableEq a] [Fintype l] [DecidableEq l]
    [Fintype b] [DecidableEq b] (U : Matrix (a × b) (a × b) ℂ) (hUU : Uᴴ * U = 1) :
    (liftU (l := l) U)ᴴ * liftU (l := l) U = 1 := by
  ext ⟨i1, i2, i3⟩ ⟨j1, j2, j3⟩
  have h := congrFun (congrFun hUU (i1, i3)) (j1, j3)
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type] at h
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, liftU, Matrix.of_apply,
    Fintype.sum_prod_type]
  by_cases hk : i2 = j2
  · subst hk
    rw [Finset.sum_comm, Finset.sum_eq_single i2]
    · simp only [if_true]
      rw [h, Matrix.one_apply, Matrix.one_apply]
      simp [Prod.ext_iff]
    · intro k _ hk'
      apply Finset.sum_eq_zero; intro r _
      apply Finset.sum_eq_zero; intro x _
      rw [if_neg hk', star_zero, zero_mul]
    · simp
  · rw [Matrix.one_apply, if_neg (fun e => hk (by simp only [Prod.mk.injEq] at e; exact e.2.1))]
    apply Finset.sum_eq_zero; intro r _
    apply Finset.sum_eq_zero; intro k _
    apply Finset.sum_eq_zero; intro x _
    by_cases h1 : k = i2
    · rw [if_neg (show ¬ k = j2 from fun e => hk (h1 ▸ e)), mul_zero]
    · rw [if_neg h1, star_zero, zero_mul]

lemma ptr_trace {a l b : Type} [Fintype a] [DecidableEq a] [Fintype l] [DecidableEq l]
    [Fintype b] [DecidableEq b] (Z : Matrix (a × (l × b)) (a × (l × b)) ℂ)
    (U : Matrix (a × b) (a × b) ℂ) : (ptr Z * U).trace = (Z * liftU (l := l) U).trace := by
  have hR : ∀ i : a × (l × b), ∑ j, Z i j * liftU (l := l) U j i =
      ∑ r', ∑ y, Z i (r', (i.2.1, y)) * U (r', y) (i.1, i.2.2) := by
    intro i
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro r' _
    rw [Fintype.sum_prod_type, Finset.sum_eq_single i.2.1]
    · simp [liftU]
    · intro k' _ hk'
      apply Finset.sum_eq_zero; intro y _
      simp [liftU, hk']
    · simp
  have hL : ∀ i' : a × b, ∑ j', ptr Z i' j' * U j' i' =
      ∑ r', ∑ y, ∑ k, Z (i'.1, (k, i'.2)) (r', (k, y)) * U (r', y) i' := by
    intro i'
    rw [Fintype.sum_prod_type]
    simp [ptr, Finset.sum_mul]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  simp_rw [hL, hR]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro r _
  rw [Fintype.sum_prod_type]
  calc ∑ x, ∑ r', ∑ y, ∑ k, Z (r, (k, x)) (r', (k, y)) * U (r', y) (r, x)
      = ∑ x, ∑ r', ∑ k, ∑ y, Z (r, (k, x)) (r', (k, y)) * U (r', y) (r, x) := by
        apply Finset.sum_congr rfl; intro x _
        apply Finset.sum_congr rfl; intro r' _
        exact Finset.sum_comm
    _ = ∑ x, ∑ k, ∑ r', ∑ y, Z (r, (k, x)) (r', (k, y)) * U (r', y) (r, x) := by
        apply Finset.sum_congr rfl; intro x _
        exact Finset.sum_comm
    _ = ∑ k, ∑ x, ∑ r', ∑ y, Z (r, (k, x)) (r', (k, y)) * U (r', y) (r, x) := Finset.sum_comm

lemma ptr_contract {a l b : Type} [Fintype a] [DecidableEq a] [Fintype l] [DecidableEq l]
    [Fintype b] [DecidableEq b] (Z : Matrix (a × (l × b)) (a × (l × b)) ℂ) :
    WildeQIT.traceNorm (ptr Z) ≤ WildeQIT.traceNorm Z := by
  obtain ⟨⟨⟨U, hU, hUeq⟩, -⟩, -⟩ := BenyOreshkov.AQEC.traceNorm_dual (ptr Z)
  have hUU : Uᴴ * U = 1 := (Matrix.mem_unitaryGroup_iff').mp hU
  rw [hUeq, ptr_trace]
  exact (BenyOreshkov.AQEC.traceNorm_dual Z).2 _ (le_of_eq (liftU_unitary U hUU))

/-! ### The Lindbladian -/

section Lind

variable {a : Type} [Fintype a] [DecidableEq a]

/-- `X ↦ AX` on the matrix-unit basis. -/
def GLf (A : Op a) : Op (a × a) := Matrix.of fun x y => A x.1 y.1 * (if x.2 = y.2 then 1 else 0)
/-- `X ↦ XA` on the matrix-unit basis. -/
def GRf (A : Op a) : Op (a × a) := Matrix.of fun x y => (if x.1 = y.1 then 1 else 0) * A y.2 x.2
/-- `X ↦ AXA†` on the matrix-unit basis. -/
def GSf (A : Op a) : Op (a × a) := Matrix.of fun x y => A x.1 y.1 * star (A x.2 y.2)

lemma sA_add (M N : Op (a × a)) (X : Op a) :
    superApply (M + N) X = superApply M X + superApply N X := by
  ext i k; simp [superApply, add_mul, Finset.sum_add_distrib]

lemma sA_sub (M N : Op (a × a)) (X : Op a) :
    superApply (M - N) X = superApply M X - superApply N X := by
  ext i k; simp [superApply, sub_mul, Finset.sum_sub_distrib]

lemma sA_smul (c : ℂ) (M : Op (a × a)) (X : Op a) :
    superApply (c • M) X = c • superApply M X := by
  ext i k; simp [superApply, Finset.mul_sum, mul_assoc]

lemma sA_sum {m : ℕ} (M : Fin m → Op (a × a)) (X : Op a) :
    superApply (∑ j, M j) X = ∑ j, superApply (M j) X := by
  ext i k; simp [superApply, Matrix.sum_apply, Finset.sum_mul]; rw [Finset.sum_comm]

lemma sA_GL (A X : Op a) : superApply (GLf A) X = A * X := by
  ext i k
  simp [superApply, GLf, Fintype.sum_prod_type, Matrix.mul_apply]

lemma sA_GR (A X : Op a) : superApply (GRf A) X = X * A := by
  ext i k
  simp [superApply, GRf, Fintype.sum_prod_type, Matrix.mul_apply]
  apply Finset.sum_congr rfl; intro y _; ring

lemma sA_GS (A X : Op a) : superApply (GSf A) X = A * X * Aᴴ := by
  ext i k
  simp only [superApply, GSf, Fintype.sum_prod_type, Matrix.mul_apply, Matrix.of_apply,
    Matrix.conjTranspose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro y _
  apply Finset.sum_congr rfl; intro x _
  ring

lemma generator_dec {m : ℕ} (H : Op a) (L : Fin m → Op a) :
    generator H L = (-Complex.I) • (GLf H - GRf H) +
      ∑ j, (GSf (L j) - (1 / 2 : ℂ) • (GLf ((L j)ᴴ * L j) + GRf ((L j)ᴴ * L j))) := by
  ext x y
  simp only [generator, GLf, GRf, GSf, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.sum_apply, Matrix.of_apply, smul_eq_mul]

lemma lind_expand {m : ℕ} (H : Op a) (L : Fin m → Op a) (X : Op a) :
    lindApply H L X = (-Complex.I) • (H * X - X * H) +
      ∑ j, (L j * X * (L j)ᴴ - (1 / 2 : ℂ) • ((L j)ᴴ * L j * X + X * ((L j)ᴴ * L j))) := by
  rw [lindApply, generator_dec, sA_add, sA_smul, sA_sub, sA_GL, sA_GR, sA_sum]
  congr 1
  apply Finset.sum_congr rfl; intro j _
  rw [sA_sub, sA_GS, sA_smul, sA_add, sA_GL, sA_GR]

end Lind

section Jump

variable {ι : Type} [Fintype ι] [DecidableEq ι] {m : ℕ}

lemma jump_sum (L : Fin m → Op ι) (X : Op ι) :
    ∑ j, L j * X * (L j)ᴴ = traceE (stackB L * X * (stackB L)ᴴ) := by
  ext x y
  simp only [traceE, Matrix.sum_apply]
  rw [Fin.sum_univ_succ]
  have h0 : (stackB L * X * (stackB L)ᴴ) (0, x) (0, y) = 0 := by
    simp [Matrix.mul_apply, stackB]
  rw [h0, zero_add]
  apply Finset.sum_congr rfl; intro j _
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, stackB]
  simp [Fin.succ_ne_zero]

lemma jump_gram (L : Fin m → Op ι) : ∑ j, (L j)ᴴ * L j = (stackB L)ᴴ * stackB L := by
  ext x y
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Fintype.sum_prod_type]
  rw [Fin.sum_univ_succ]
  simp [stackB, Fin.succ_ne_zero]

lemma lind_B (H : Op ι) (L : Fin m → Op ι) (X : Op ι) :
    lindApply H L X = (-Complex.I) • (H * X - X * H) +
      (traceE (stackB L * X * (stackB L)ᴴ) - (1 / 2 : ℂ) •
        ((stackB L)ᴴ * stackB L * X + X * ((stackB L)ᴴ * stackB L))) := by
  rw [lind_expand, ← jump_sum, ← jump_gram, Finset.sum_sub_distrib, ← Finset.smul_sum,
    Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]

end Jump

/-! ### Stabilization -/

section Stab

variable {r p q n : Type} [Fintype r] [DecidableEq r] [Fintype p] [DecidableEq p]
  [Fintype q] [DecidableEq q] [Fintype n]

lemma kronL_apply (A : Matrix p q ℂ) (Y : Matrix (r × q) n ℂ) (i : r) (x : p) (c : n) :
    ((1 : Matrix r r ℂ) ⊗ₖ A * Y) (i, x) c = ∑ x1, A x x1 * Y (i, x1) c := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single i]
  · simp [Matrix.kroneckerMap_apply]
  · intro i' _ hi'; simp [Matrix.kroneckerMap_apply, Matrix.one_apply, Ne.symm hi']
  · simp

lemma kronR_apply (Y : Matrix n (r × p) ℂ) (A : Matrix p q ℂ) (c : n) (j : r) (y : q) :
    (Y * (1 : Matrix r r ℂ) ⊗ₖ A) c (j, y) = ∑ x2, Y c (j, x2) * A x2 y := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single j]
  · simp [Matrix.kroneckerMap_apply]
  · intro j' _ hj'; simp [Matrix.kroneckerMap_apply, Matrix.one_apply, hj']
  · simp

end Stab

lemma kron_sub {r p q : Type} [DecidableEq r] (A B : Matrix p q ℂ) :
    (1 : Matrix r r ℂ) ⊗ₖ (A - B) = (1 : Matrix r r ℂ) ⊗ₖ A - (1 : Matrix r r ℂ) ⊗ₖ B := by
  ext i j
  simp [Matrix.kroneckerMap_apply, mul_sub]

lemma ptr_sub {a l b : Type} [Fintype l] (Z1 Z2 : Matrix (a × (l × b)) (a × (l × b)) ℂ) :
    ptr (Z1 - Z2) = ptr Z1 - ptr Z2 := by
  ext i j
  simp [ptr, Finset.sum_sub_distrib]

lemma norm_one_le' {n : Type} [Fintype n] [DecidableEq n] : ‖(1 : Matrix n n ℂ)‖ ≤ 1 :=
  unitary_norm_le 1 (one_mem _)

lemma holderL {n p : Type} [Fintype n] [DecidableEq n] [Fintype p] [DecidableEq p]
    (A : Matrix n n ℂ) (Y : Matrix n n ℂ) :
    WildeQIT.traceNorm (A * Y) ≤ ‖A‖ * WildeQIT.traceNorm Y := by
  have h := holder A Y (1 : Matrix n n ℂ)
  rw [Matrix.mul_one] at h
  calc WildeQIT.traceNorm (A * Y) ≤ ‖A‖ * ‖(1 : Matrix n n ℂ)‖ * WildeQIT.traceNorm Y := h
    _ ≤ ‖A‖ * 1 * WildeQIT.traceNorm Y := by
        gcongr
        · exact tn_nonneg Y
        · exact norm_one_le'
    _ = _ := by ring

lemma holderR {n : Type} [Fintype n] [DecidableEq n] (Y A : Matrix n n ℂ) :
    WildeQIT.traceNorm (Y * A) ≤ ‖A‖ * WildeQIT.traceNorm Y := by
  have h := holder (1 : Matrix n n ℂ) Y A
  rw [Matrix.one_mul] at h
  calc WildeQIT.traceNorm (Y * A) ≤ ‖(1 : Matrix n n ℂ)‖ * ‖A‖ * WildeQIT.traceNorm Y := h
    _ ≤ 1 * ‖A‖ * WildeQIT.traceNorm Y := by
        gcongr
        · exact tn_nonneg Y
        · exact norm_one_le'
    _ = _ := by ring

end R82Aux

open R82Aux in
/-- Remark 8.2 (Lipschitz bounds from `H` and `B`), arXiv:2609.18757v2, p. 35: if `H(s)` is
Hermitian, `‖B(s)‖ ≤ α_B` on `[0, T]`, and `H`, `B` are Lipschitz on `[0, T]` with constants `L_H`,
`L_B`, then `‖L_s − L_r‖_⋄ ≤ (2L_H + 4α_B L_B)|s − r|` for all `r, s ∈ [0, T]`, i.e. (96) holds
with `L_L = 2L_H + 4α_B L_B`. -/
theorem solution {ι : Type} [Fintype ι] [DecidableEq ι] {m : ℕ} (H : ℝ → Op ι)
    (L : ℝ → Fin m → Op ι) (T αB LH LB : ℝ)
    (hH : ∀ s ∈ Set.Icc 0 T, (H s).IsHermitian)
    (hB : ∀ s ∈ Set.Icc 0 T, spectral (stackB (L s)) ≤ αB)
    (hLH : ∀ r ∈ Set.Icc 0 T, ∀ s ∈ Set.Icc 0 T, spectral (H s - H r) ≤ LH * |s - r|)
    (hLB : ∀ r ∈ Set.Icc 0 T, ∀ s ∈ Set.Icc 0 T,
      spectral (stackB (L s) - stackB (L r)) ≤ LB * |s - r|) :
    ∀ r ∈ Set.Icc 0 T, ∀ s ∈ Set.Icc 0 T,
      RandomDimReduction.Channel.diamond
          (fun X => lindApply (H s) (L s) X - lindApply (H r) (L r) X) ≤
        ENNReal.ofReal ((2 * LH + 4 * αB * LB) * |s - r|) := by
  intro r hr s hs
  set dH := H s - H r with hdH
  set Bs := stackB (L s) with hBs
  set Br := stackB (L r) with hBr
  set K := Bsᴴ * Bs - Brᴴ * Br with hK
  have hdecomp : ∀ X : Op ι, lindApply (H s) (L s) X - lindApply (H r) (L r) X =
      (-Complex.I) • (dH * X - X * dH) + (traceE (Bs * X * Bsᴴ) - traceE (Br * X * Brᴴ)) -
        (1 / 2 : ℂ) • (K * X + X * K) := by
    intro X
    rw [lind_B, lind_B, hdH, hK]
    simp only [Matrix.sub_mul, Matrix.mul_sub, smul_sub, smul_add]
    abel
  have hstab : ∀ Y : Op (ι × ι), RandomDimReduction.Channel.stabilize
      (fun X => lindApply (H s) (L s) X - lindApply (H r) (L r) X) Y =
      (-Complex.I) • ((1 : Op ι) ⊗ₖ dH * Y - Y * (1 : Op ι) ⊗ₖ dH) +
        (ptr ((1 : Op ι) ⊗ₖ Bs * Y * (1 : Op ι) ⊗ₖ Bsᴴ) -
          ptr ((1 : Op ι) ⊗ₖ Br * Y * (1 : Op ι) ⊗ₖ Brᴴ)) -
        (1 / 2 : ℂ) • ((1 : Op ι) ⊗ₖ K * Y + Y * (1 : Op ι) ⊗ₖ K) := by
    intro Y
    ext ⟨i, x⟩ ⟨j, y⟩
    simp only [RandomDimReduction.Channel.stabilize]
    erw [hdecomp (Matrix.of fun x y => Y (i, x) (j, y))]
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, ptr, traceE]
    simp only [kronR_apply]
    simp only [kronL_apply]
    simp only [Matrix.mul_apply, Matrix.of_apply]
  have hBsn : ‖Bs‖ ≤ αB := hB s hs
  have hBrn : ‖Br‖ ≤ αB := hB r hr
  have hdHn : ‖dH‖ ≤ LH * |s - r| := hLH r hr s hs
  have hdBn : ‖Bs - Br‖ ≤ LB * |s - r| := hLB r hr s hs
  have hKn : ‖K‖ ≤ ‖Bs - Br‖ * ‖Bs‖ + ‖Br‖ * ‖Bs - Br‖ := by
    have hKe : K = (Bs - Br)ᴴ * Bs + Brᴴ * (Bs - Br) := by
      rw [hK, Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub]; abel
    rw [hKe]
    calc ‖(Bs - Br)ᴴ * Bs + Brᴴ * (Bs - Br)‖ ≤ ‖(Bs - Br)ᴴ * Bs‖ + ‖Brᴴ * (Bs - Br)‖ :=
          norm_add_le _ _
      _ ≤ ‖(Bs - Br)ᴴ‖ * ‖Bs‖ + ‖Brᴴ‖ * ‖Bs - Br‖ :=
          add_le_add (Matrix.l2_opNorm_mul _ _) (Matrix.l2_opNorm_mul _ _)
      _ = _ := by rw [Matrix.l2_opNorm_conjTranspose, Matrix.l2_opNorm_conjTranspose]
  have hbound : ∀ Y : Op (ι × ι), WildeQIT.traceNorm (RandomDimReduction.Channel.stabilize
      (fun X => lindApply (H s) (L s) X - lindApply (H r) (L r) X) Y) ≤
      (2 * ‖dH‖ + 2 * (‖Bs - Br‖ * ‖Bs‖ + ‖Br‖ * ‖Bs - Br‖)) * WildeQIT.traceNorm Y := by
    intro Y
    rw [hstab]
    have hY := tn_nonneg Y
    have t1 : WildeQIT.traceNorm ((-Complex.I) • ((1 : Op ι) ⊗ₖ dH * Y - Y * (1 : Op ι) ⊗ₖ dH)) ≤
        2 * ‖dH‖ * WildeQIT.traceNorm Y := by
      have k1 := kron_norm_le (a := ι) dH
      calc _ ≤ ‖-Complex.I‖ * WildeQIT.traceNorm ((1 : Op ι) ⊗ₖ dH * Y - Y * (1 : Op ι) ⊗ₖ dH) :=
            tn_smul_le _ _
        _ = WildeQIT.traceNorm ((1 : Op ι) ⊗ₖ dH * Y - Y * (1 : Op ι) ⊗ₖ dH) := by
            rw [norm_neg, Complex.norm_I, one_mul]
        _ ≤ WildeQIT.traceNorm ((1 : Op ι) ⊗ₖ dH * Y) + WildeQIT.traceNorm (Y * (1 : Op ι) ⊗ₖ dH) :=
            tn_sub_le _ _
        _ ≤ ‖(1 : Op ι) ⊗ₖ dH‖ * WildeQIT.traceNorm Y + ‖(1 : Op ι) ⊗ₖ dH‖ * WildeQIT.traceNorm Y :=
            add_le_add (holderL (p := ι × ι) _ _) (holderR _ _)
        _ ≤ ‖dH‖ * WildeQIT.traceNorm Y + ‖dH‖ * WildeQIT.traceNorm Y := by
            apply add_le_add <;> exact mul_le_mul_of_nonneg_right k1 hY
        _ = 2 * ‖dH‖ * WildeQIT.traceNorm Y := by ring
    have t2 : WildeQIT.traceNorm (ptr ((1 : Op ι) ⊗ₖ Bs * Y * (1 : Op ι) ⊗ₖ Bsᴴ) -
          ptr ((1 : Op ι) ⊗ₖ Br * Y * (1 : Op ι) ⊗ₖ Brᴴ)) ≤
        (‖Bs - Br‖ * ‖Bs‖ + ‖Br‖ * ‖Bs - Br‖) * WildeQIT.traceNorm Y := by
      rw [← ptr_sub]
      have e : (1 : Op ι) ⊗ₖ Bs * Y * (1 : Op ι) ⊗ₖ Bsᴴ - (1 : Op ι) ⊗ₖ Br * Y * (1 : Op ι) ⊗ₖ Brᴴ =
          (1 : Op ι) ⊗ₖ (Bs - Br) * Y * (1 : Op ι) ⊗ₖ Bsᴴ +
            (1 : Op ι) ⊗ₖ Br * Y * (1 : Op ι) ⊗ₖ (Bs - Br)ᴴ := by
        rw [kron_sub, Matrix.conjTranspose_sub, kron_sub]
        simp only [Matrix.sub_mul, Matrix.mul_sub]
        abel
      have k1 := kron_norm_le (a := ι) (Bs - Br)
      have k2 := kron_norm_le (a := ι) Bsᴴ
      have k3 := kron_norm_le (a := ι) Br
      have k4 := kron_norm_le (a := ι) (Bs - Br)ᴴ
      rw [Matrix.l2_opNorm_conjTranspose] at k2 k4
      calc _ ≤ WildeQIT.traceNorm ((1 : Op ι) ⊗ₖ Bs * Y * (1 : Op ι) ⊗ₖ Bsᴴ -
              (1 : Op ι) ⊗ₖ Br * Y * (1 : Op ι) ⊗ₖ Brᴴ) := ptr_contract _
        _ = WildeQIT.traceNorm ((1 : Op ι) ⊗ₖ (Bs - Br) * Y * (1 : Op ι) ⊗ₖ Bsᴴ +
              (1 : Op ι) ⊗ₖ Br * Y * (1 : Op ι) ⊗ₖ (Bs - Br)ᴴ) := by rw [e]
        _ ≤ WildeQIT.traceNorm ((1 : Op ι) ⊗ₖ (Bs - Br) * Y * (1 : Op ι) ⊗ₖ Bsᴴ) +
              WildeQIT.traceNorm ((1 : Op ι) ⊗ₖ Br * Y * (1 : Op ι) ⊗ₖ (Bs - Br)ᴴ) := tn_add_le _ _
        _ ≤ ‖(1 : Op ι) ⊗ₖ (Bs - Br)‖ * ‖(1 : Op ι) ⊗ₖ Bsᴴ‖ * WildeQIT.traceNorm Y +
              ‖(1 : Op ι) ⊗ₖ Br‖ * ‖(1 : Op ι) ⊗ₖ (Bs - Br)ᴴ‖ * WildeQIT.traceNorm Y :=
            add_le_add (holder _ _ _) (holder _ _ _)
        _ ≤ ‖Bs - Br‖ * ‖Bs‖ * WildeQIT.traceNorm Y + ‖Br‖ * ‖Bs - Br‖ * WildeQIT.traceNorm Y := by
            apply add_le_add
            · apply mul_le_mul_of_nonneg_right _ hY
              exact mul_le_mul k1 k2 (norm_nonneg _) (norm_nonneg _)
            · apply mul_le_mul_of_nonneg_right _ hY
              exact mul_le_mul k3 k4 (norm_nonneg _) (norm_nonneg _)
        _ = _ := by ring
    have t3 : WildeQIT.traceNorm ((1 / 2 : ℂ) • ((1 : Op ι) ⊗ₖ K * Y + Y * (1 : Op ι) ⊗ₖ K)) ≤
        ‖K‖ * WildeQIT.traceNorm Y := by
      have k1 := kron_norm_le (a := ι) K
      calc _ ≤ ‖(1 / 2 : ℂ)‖ * WildeQIT.traceNorm ((1 : Op ι) ⊗ₖ K * Y + Y * (1 : Op ι) ⊗ₖ K) :=
            tn_smul_le _ _
        _ ≤ ‖(1 / 2 : ℂ)‖ * (WildeQIT.traceNorm ((1 : Op ι) ⊗ₖ K * Y) +
              WildeQIT.traceNorm (Y * (1 : Op ι) ⊗ₖ K)) :=
            mul_le_mul_of_nonneg_left (tn_add_le _ _) (norm_nonneg _)
        _ ≤ ‖(1 / 2 : ℂ)‖ * (‖K‖ * WildeQIT.traceNorm Y + ‖K‖ * WildeQIT.traceNorm Y) := by
            apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
            apply add_le_add
            · exact le_trans (holderL (p := ι × ι) _ _) (mul_le_mul_of_nonneg_right k1 hY)
            · exact le_trans (holderR _ _) (mul_le_mul_of_nonneg_right k1 hY)
        _ = ‖K‖ * WildeQIT.traceNorm Y := by
            rw [norm_div, norm_one, Complex.norm_ofNat]; ring
    calc _ ≤ WildeQIT.traceNorm ((-Complex.I) • ((1 : Op ι) ⊗ₖ dH * Y - Y * (1 : Op ι) ⊗ₖ dH) +
            (ptr ((1 : Op ι) ⊗ₖ Bs * Y * (1 : Op ι) ⊗ₖ Bsᴴ) -
              ptr ((1 : Op ι) ⊗ₖ Br * Y * (1 : Op ι) ⊗ₖ Brᴴ))) +
          WildeQIT.traceNorm ((1 / 2 : ℂ) • ((1 : Op ι) ⊗ₖ K * Y + Y * (1 : Op ι) ⊗ₖ K)) :=
          tn_sub_le _ _
      _ ≤ (2 * ‖dH‖ * WildeQIT.traceNorm Y +
            (‖Bs - Br‖ * ‖Bs‖ + ‖Br‖ * ‖Bs - Br‖) * WildeQIT.traceNorm Y) +
          ‖K‖ * WildeQIT.traceNorm Y :=
          add_le_add (le_trans (tn_add_le _ _) (add_le_add t1 t2)) t3
      _ ≤ _ := by nlinarith [hKn, hY]
  have hc0 : 0 ≤ 2 * ‖dH‖ + 2 * (‖Bs - Br‖ * ‖Bs‖ + ‖Br‖ * ‖Bs - Br‖) := by positivity
  have hc_le : 2 * ‖dH‖ + 2 * (‖Bs - Br‖ * ‖Bs‖ + ‖Br‖ * ‖Bs - Br‖) ≤
      (2 * LH + 4 * αB * LB) * |s - r| := by
    have h1 : ‖Bs - Br‖ * ‖Bs‖ ≤ LB * |s - r| * αB :=
      mul_le_mul hdBn hBsn (norm_nonneg _) (le_trans (norm_nonneg _) hdBn)
    have h2 : ‖Br‖ * ‖Bs - Br‖ ≤ αB * (LB * |s - r|) :=
      mul_le_mul hBrn hdBn (norm_nonneg _) (le_trans (norm_nonneg _) hBrn)
    nlinarith
  unfold RandomDimReduction.Channel.diamond
  apply iSup₂_le
  intro Y hY
  apply ENNReal.ofReal_le_ofReal
  have hY' : WildeQIT.traceNorm Y ≤ 1 := by
    rw [← tn_eq]; convert hY
  have key : QAlgorithms.traceNorm (RandomDimReduction.Channel.stabilize
      (fun X => lindApply (H s) (L s) X - lindApply (H r) (L r) X) Y) ≤
      (2 * LH + 4 * αB * LB) * |s - r| := by
    rw [tn_eq]
    calc _ ≤ _ := hbound Y
      _ ≤ (2 * ‖dH‖ + 2 * (‖Bs - Br‖ * ‖Bs‖ + ‖Br‖ * ‖Bs - Br‖)) * 1 :=
          mul_le_mul_of_nonneg_left hY' hc0
      _ ≤ _ := by linarith
  convert key
