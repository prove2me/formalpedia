-- Prove2me | solution 1 for QuantumCycleColoring.FourColor.theorem_6_5
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T06:57:27.518038+00:00
-- url     : https://prove2.me/submissions/fed9b1e8-073c-4391-8bcc-bae418161799
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_f9.hex_35.Def_FuchsVdGraaf_IsPOVM
import Definitions.hex_21.hex_b2.Def_QuantumCycleColoring_FourColor_MatrixAnalysis
import Definitions.hex_f3.hex_38.Def_QuantumCycleColoring_FourColor_CycleAlgorithm
import Theorems.hex_cd.hex_60.Thm_QuantumCycleColoring_FourColor_lemma_4_2
import Theorems.hex_95.hex_18.Thm_QuantumCycleColoring_FourColor_lemma_4_9
import Theorems.hex_6d.hex_10.Thm_QuantumCycleColoring_FourColor_lemma_6_3
import Theorems.hex_9b.hex_60.Thm_QuantumCycleColoring_FourColor_theorem_5_6
import Theorems.hex_f0.hex_bb.Thm_QuantumCycleColoring_FourColor_lemma_3_7
import Theorems.hex_11.hex_24.Thm_QuantumCycleColoring_FourColor_lemma_6_7
import Theorems.hex_a2.hex_46.Thm_QuantumCycleColoring_FourColor_collision_eq_energy
import Theorems.hex_7b.hex_d0.Thm_QuantumCycleColoring_FourColor_normal_form_eq_26

open scoped Kronecker ComplexOrder
open QuantumCycleColoring.FourColor Matrix Filter Topology

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace QuantumCycleColoring.FourColor.T65

variable {d : Type} [Fintype d] [DecidableEq d]

/-! ### Basic PSD facts -/

lemma trace_mul_psd {n : Type} [Fintype n] [DecidableEq n] (A B : Matrix n n ℂ)
    (hA : A.PosSemidef) (hB : B.PosSemidef) : 0 ≤ (A * B).trace.re := by
  obtain ⟨r, v, hv⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp hB
  rw [hv, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
  refine Finset.sum_nonneg fun i _ => ?_
  have h1 : (A * vecMulVec (v i) (star (v i))).trace = star (v i) ⬝ᵥ (A *ᵥ v i) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.vecMulVec_apply,
      dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [h1]
  exact (Complex.nonneg_iff.mp (hA.dotProduct_mulVec_nonneg (v i))).1

/-- `Re Tr(K W) ≤ Re Tr K` for `K ⪰ 0` and `W ⪯ I`. -/
lemma trace_mul_le {n : Type} [Fintype n] [DecidableEq n] (K W : Matrix n n ℂ)
    (hK : K.PosSemidef) (hW1 : (1 - W).PosSemidef) : (K * W).trace.re ≤ K.trace.re := by
  have h := trace_mul_psd (1 - W) K hW1 hK
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, Complex.sub_re, Matrix.trace_mul_comm W K] at h
  linarith

lemma lin_norm_sq_le {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (T : E →ₗ[ℂ] E) (hT : T.IsPositive) (hS : (1 - T).IsPositive) (v : E) :
    ‖T v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
  have hsymm := hT.isSymmetric
  have ha := hT.re_inner_nonneg_left (v - T v)
  have hb := hS.re_inner_nonneg_left (T v)
  have hc := hS.re_inner_nonneg_left v
  simp only [LinearMap.sub_apply, Module.End.one_apply, map_sub, inner_sub_left,
    inner_sub_right] at ha hb hc
  have e1 : inner ℂ (T (T v)) v = inner ℂ (T v) (T v) := hsymm _ _
  have e2 : inner ℂ (T v) v = inner ℂ v (T v) := hsymm _ _
  rw [e1, e2] at ha
  rw [e2] at hc
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ)]
  linarith

lemma op_bound {ι : Type} [Fintype ι] [DecidableEq ι] (T : Matrix ι ι ℂ) (hT : T.PosSemidef)
    (hT1 : (1 - T).PosSemidef) (v : EuclideanSpace ℂ ι) :
    ‖Matrix.toEuclideanLin T v‖ ≤ ‖v‖ := by
  have hL : (Matrix.toEuclideanLin T).IsPositive := Matrix.isPositive_toEuclideanLin_iff.mpr hT
  have hS : (Matrix.toEuclideanLin (1 - T)).IsPositive :=
    Matrix.isPositive_toEuclideanLin_iff.mpr hT1
  have h1 : Matrix.toEuclideanLin (1 - T) = 1 - Matrix.toEuclideanLin T := by
    rw [map_sub]
    congr 1
    ext w i
    simp
  rw [h1] at hS
  have := lin_norm_sq_le _ hL hS v
  nlinarith [norm_nonneg (Matrix.toEuclideanLin T v), norm_nonneg v]

/-- Trace-norm duality (Hölder): `|Tr(X W)| ≤ ‖X‖₁` for `0 ⪯ W ⪯ I`. -/
lemma trace_dual {n : Type} [Fintype n] [DecidableEq n] (X W : Matrix n n ℂ)
    (hW : W.PosSemidef) (hW1 : (1 - W).PosSemidef) :
    ‖(X * W).trace‖ ≤ traceNorm X := by
  set hH := Matrix.isHermitian_conjTranspose_mul_self X with hHdef
  set U : Matrix n n ℂ := (hH.eigenvectorUnitary : Matrix n n ℂ) with hUdef
  have hU : U * star U = 1 := Unitary.coe_mul_star_self _
  set v : n → (n → ℂ) := fun i => (hH.eigenvectorBasis i).ofLp with hv
  have hUv : ∀ j i, U j i = v i j := fun j i => hH.eigenvectorUnitary_apply j i
  have htr : (X * W).trace = ∑ i, star (v i) ⬝ᵥ (W *ᵥ (X *ᵥ v i)) := by
    have h1 : (X * W).trace = (star U * (W * X) * U).trace := by
      rw [trace_mul_cycle, hU, Matrix.one_mul, trace_mul_comm]
    rw [h1]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.star_apply, hUv,
      dotProduct, Matrix.mulVec, Pi.star_apply, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    refine Finset.sum_congr rfl fun l _ => ?_
    ring
  have hterm : ∀ i, ‖star (v i) ⬝ᵥ (W *ᵥ (X *ᵥ v i))‖ ≤ Real.sqrt (hH.eigenvalues i) := by
    intro i
    set y : n → ℂ := X *ᵥ v i with hy
    have hnv : ‖(WithLp.toLp 2 (v i) : EuclideanSpace ℂ n)‖ = 1 := by
      have := hH.eigenvectorBasis.orthonormal.1 i
      simpa [hv] using this
    have hin : star (v i) ⬝ᵥ (W *ᵥ y) = inner ℂ (WithLp.toLp 2 (v i) : EuclideanSpace ℂ n)
        (Matrix.toEuclideanLin W (WithLp.toLp 2 y)) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
      simp
    have hny : ‖(WithLp.toLp 2 y : EuclideanSpace ℂ n)‖ ^ 2 = hH.eigenvalues i := by
      rw [hH.eigenvalues_eq i]
      have e1 : ‖(WithLp.toLp 2 y : EuclideanSpace ℂ n)‖ ^ 2 =
          RCLike.re (inner ℂ (WithLp.toLp 2 y : EuclideanSpace ℂ n) (WithLp.toLp 2 y)) := by
        rw [inner_self_eq_norm_sq_to_K]; norm_cast
      rw [e1, EuclideanSpace.inner_eq_star_dotProduct]
      congr 1
      simp only [hy, hv]
      rw [dotProduct_comm, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
    calc ‖star (v i) ⬝ᵥ (W *ᵥ y)‖
        ≤ ‖(WithLp.toLp 2 (v i) : EuclideanSpace ℂ n)‖ *
            ‖Matrix.toEuclideanLin W (WithLp.toLp 2 y)‖ := by
          rw [hin]; exact norm_inner_le_norm _ _
      _ ≤ 1 * ‖(WithLp.toLp 2 y : EuclideanSpace ℂ n)‖ := by
          rw [hnv]; gcongr; exact op_bound W hW hW1 _
      _ = Real.sqrt (hH.eigenvalues i) := by
          rw [one_mul, ← hny, Real.sqrt_sq (norm_nonneg _)]
  rw [htr]
  calc ‖∑ i, star (v i) ⬝ᵥ (W *ᵥ (X *ᵥ v i))‖
      ≤ ∑ i, ‖star (v i) ⬝ᵥ (W *ᵥ (X *ᵥ v i))‖ := norm_sum_le _ _
    _ ≤ ∑ i, Real.sqrt (hH.eigenvalues i) := Finset.sum_le_sum fun i _ => hterm i
    _ = traceNorm X := rfl

/-! ### Index identities for the energy -/

lemma ptraceA_apply' (M : Matrix (d × d) (d × d) ℂ) (j j' : d) :
    ptraceA M j j' = ∑ i, M (i, j) (i, j') := rfl

lemma ptraceB_apply' (M : Matrix (d × d) (d × d) ℂ) (i i' : d) :
    ptraceB M i i' = ∑ j, M (i, j) (i', j) := rfl

lemma sum_ite_cc {ι : Type} [Fintype ι] (c : Prop) [Decidable c] (f : ι → ℂ) :
    ∑ i, (if c then f i else 0) = if c then ∑ i, f i else 0 := by
  split_ifs <;> simp

lemma energyA_apply (Λ : Matrix d d ℂ) (X : Matrix (d × d) (d × d) ℂ) (b c : d) :
    energyA Λ X b c = ∑ i, ∑ k, ∑ j, Λ i j * Λ j k * X (k, c) (i, b) := by
  simp only [energyA, Matrix.transpose_apply, ptraceA_apply', Matrix.mul_apply,
    Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one,
    mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true,
    Finset.sum_mul]

lemma energyB_apply (Λ : Matrix d d ℂ) (Y : Matrix (d × d) (d × d) ℂ) (e e' : d) :
    energyB Λ Y e e' = ∑ j, ∑ q, ∑ s, conjM Λ j s * conjM Λ s q * Y (e, q) (e', j) := by
  simp only [energyB, ptraceB_apply', Matrix.mul_apply,
    Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one,
    mul_zero, ite_mul, zero_mul, one_mul, sum_ite_cc, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, Finset.sum_mul]

lemma trace_ptraceA_mul (M : Matrix (d × d) (d × d) ℂ) (W : Matrix d d ℂ) :
    (ptraceA M * W).trace = (M * ((1 : Matrix d d ℂ) ⊗ₖ W)).trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, ptraceA_apply', Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_zero,
    Finset.sum_mul]
  have h : ∀ x x₁ : d, (∑ x₂ : d, ∑ x₃ : d,
      if x₂ = x then M (x, x₁) (x₂, x₃) * W x₃ x₁ else 0) = ∑ x₃, M (x, x₁) (x, x₃) * W x₃ x₁ := by
    intro x x₁
    rw [Finset.sum_eq_single x]
    · simp
    · intro b _ hb; simp [hb]
    · simp
  rw [Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun x₁ _ => h x x₁))]
  calc ∑ i, ∑ j, ∑ a, M (a, i) (a, j) * W j i = ∑ i, ∑ a, ∑ j, M (a, i) (a, j) * W j i :=
        Finset.sum_congr rfl (fun i _ => Finset.sum_comm)
    _ = ∑ a, ∑ i, ∑ j, M (a, i) (a, j) * W j i := Finset.sum_comm

lemma trace_ptraceB_mul (M : Matrix (d × d) (d × d) ℂ) (W : Matrix d d ℂ) :
    (ptraceB M * W).trace = (M * (W ⊗ₖ (1 : Matrix d d ℂ))).trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, ptraceB_apply', Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_mul,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.sum_comm]

lemma sum5 {α : Type} [Fintype α] (f : α → α → α → α → α → ℂ) :
    (∑ a, ∑ b, ∑ c, ∑ e, ∑ g, f a b c e g) =
      ∑ t : α × α × α × α × α, f t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2 := by
  simp only [Fintype.sum_prod_type]

/-- index permutation for `lam_energyB` -/
def permB (α : Type) : (α × α × α × α × α) ≃ (α × α × α × α × α) where
  toFun t := (t.2.2.2.2, t.1, t.2.2.1, t.2.1, t.2.2.2.1)
  invFun s := (s.2.1, s.2.2.2.1, s.2.2.1, s.2.2.2.2, s.1)
  left_inv _ := rfl
  right_inv _ := rfl

/-- index permutation for `lam_energyA` -/
def permA (α : Type) : (α × α × α × α × α) ≃ (α × α × α × α × α) where
  toFun t := (t.2.2.2.2, t.2.2.1, t.2.1, t.2.2.2.1, t.1)
  invFun s := (s.2.2.2.2, s.2.2.1, s.2.1, s.2.2.2.1, s.1)
  left_inv _ := rfl
  right_inv _ := rfl

lemma conjM_herm_apply (Λ : Matrix d d ℂ) (hΛ : Λᴴ = Λ) (i j : d) : conjM Λ i j = Λ j i := by
  have := congrFun (congrFun hΛ j) i
  rw [Matrix.conjTranspose_apply] at this
  simpa [conjM] using this

/-- `Λ B Λ = Tr_ℬ((Λ ⊗ Λ̄) Y (Λ ⊗ Λ̄))`. -/
lemma lam_energyB (Λ : Matrix d d ℂ) (Y : Matrix (d × d) (d × d) ℂ) :
    Λ * energyB Λ Y * Λ = ptraceB ((Λ ⊗ₖ conjM Λ) * Y * (Λ ⊗ₖ conjM Λ)) := by
  ext a a'
  simp only [Matrix.mul_apply, energyB_apply, ptraceB_apply', Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply, Finset.sum_mul, Finset.mul_sum]
  rw [sum5, sum5]
  refine Fintype.sum_equiv (permB d) _ _ (fun t => ?_)
  simp only [permB, Equiv.coe_fn_mk]
  ring

/-- `Λ A Λ = Tr_𝒜((Λ ⊗ Λ̄) X (Λ ⊗ Λ̄))ᵀ` for Hermitian `Λ`. -/
lemma lam_energyA (Λ : Matrix d d ℂ) (hΛ : Λᴴ = Λ) (X : Matrix (d × d) (d × d) ℂ) :
    Λ * energyA Λ X * Λ = (ptraceA ((Λ ⊗ₖ conjM Λ) * X * (Λ ⊗ₖ conjM Λ)))ᵀ := by
  ext b c
  simp only [Matrix.mul_apply, energyA_apply, ptraceA_apply', Matrix.transpose_apply,
    Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Finset.sum_mul, Finset.mul_sum,
    conjM_herm_apply Λ hΛ]
  rw [sum5, sum5]
  refine Fintype.sum_equiv (permA d) _ _ (fun t => ?_)
  simp only [permA, Equiv.coe_fn_mk]
  ring

/-- The weighted operator `X̃ = (Λ ⊗ Λ̄) X (Λ ⊗ Λ̄)`. -/
noncomputable abbrev tl (Λ : Matrix d d ℂ) (X : Matrix (d × d) (d × d) ℂ) :
    Matrix (d × d) (d × d) ℂ := (Λ ⊗ₖ conjM Λ) * X * (Λ ⊗ₖ conjM Λ)

/-- The bilinear energy form `Tr(Λ A_X Λ B_Y)`. -/
noncomputable abbrev bil (Λ : Matrix d d ℂ) (X Y : Matrix (d × d) (d × d) ℂ) : ℂ :=
  (Λ * energyA Λ X * Λ * energyB Λ Y).trace

lemma bil_eq_B (Λ : Matrix d d ℂ) (hΛ : Λᴴ = Λ) (X Y : Matrix (d × d) (d × d) ℂ) :
    bil Λ X Y = (tl Λ X * ((1 : Matrix d d ℂ) ⊗ₖ (energyB Λ Y)ᵀ)).trace := by
  rw [← trace_ptraceA_mul, bil, lam_energyA Λ hΛ X, ← Matrix.trace_transpose,
    Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.trace_mul_comm]

lemma bil_eq_A (Λ : Matrix d d ℂ) (X Y : Matrix (d × d) (d × d) ℂ) :
    bil Λ X Y = (tl Λ Y * (energyA Λ X ⊗ₖ (1 : Matrix d d ℂ))).trace := by
  rw [← trace_ptraceB_mul, ← lam_energyB, bil]
  rw [show Λ * energyA Λ X * Λ * energyB Λ Y = Λ * (energyA Λ X * Λ * energyB Λ Y) by
    simp only [Matrix.mul_assoc]]
  rw [Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]


/-! ### Linearity and positivity of `A`, `B` -/

lemma energyA_add (Λ : Matrix d d ℂ) (X Y : Matrix (d × d) (d × d) ℂ) :
    energyA Λ (X + Y) = energyA Λ X + energyA Λ Y := by
  ext b c
  simp only [energyA_apply, Matrix.add_apply, mul_add, Finset.sum_add_distrib]

lemma energyB_add (Λ : Matrix d d ℂ) (X Y : Matrix (d × d) (d × d) ℂ) :
    energyB Λ (X + Y) = energyB Λ X + energyB Λ Y := by
  ext b c
  simp only [energyB_apply, Matrix.add_apply, mul_add, Finset.sum_add_distrib]

lemma energyA_sub (Λ : Matrix d d ℂ) (X Y : Matrix (d × d) (d × d) ℂ) :
    energyA Λ (X - Y) = energyA Λ X - energyA Λ Y := by
  ext b c
  simp only [energyA_apply, Matrix.sub_apply, mul_sub, Finset.sum_sub_distrib]

lemma energyB_sub (Λ : Matrix d d ℂ) (X Y : Matrix (d × d) (d × d) ℂ) :
    energyB Λ (X - Y) = energyB Λ X - energyB Λ Y := by
  ext b c
  simp only [energyB_apply, Matrix.sub_apply, mul_sub, Finset.sum_sub_distrib]

lemma energyA_smul (Λ : Matrix d d ℂ) (a : ℂ) (X : Matrix (d × d) (d × d) ℂ) :
    energyA Λ (a • X) = a • energyA Λ X := by
  ext b c
  simp only [energyA_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => by ring

lemma energyB_smul (Λ : Matrix d d ℂ) (a : ℂ) (X : Matrix (d × d) (d × d) ℂ) :
    energyB Λ (a • X) = a • energyB Λ X := by
  ext b c
  simp only [energyB_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => by ring

lemma conjM_psd {n : Type} [Fintype n] (A : Matrix n n ℂ) (hA : A.PosSemidef) :
    (conjM A).PosSemidef := by
  have h : conjM A = Aᵀ := by
    ext i j
    simp only [conjM, Matrix.map_apply, Matrix.transpose_apply]
    exact hA.1.apply j i
  rw [h]
  exact hA.transpose

lemma sq_psd {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) (hA : A.PosSemidef) :
    (A * A).PosSemidef := by
  have : A * A = Aᴴ * A := by rw [hA.1.eq]
  rw [this]
  exact Matrix.posSemidef_conjTranspose_mul_self A

lemma energyA_rank (Λ : Matrix d d ℂ) (v : d × d → ℂ) :
    energyA Λ (vecMulVec v (star v)) =
      (Matrix.of fun i j => v (i, j))ᴴ * (Λ * Λ) * (Matrix.of fun i j => v (i, j)) := by
  ext b c
  simp only [energyA_apply, Matrix.vecMulVec_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.of_apply, Pi.star_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun y _ => ?_
  ring

lemma energyB_rank (Λ : Matrix d d ℂ) (v : d × d → ℂ) :
    energyB Λ (vecMulVec v (star v)) =
      (Matrix.of fun i j => v (i, j)) * (conjM Λ * conjM Λ)ᵀ * (Matrix.of fun i j => v (i, j))ᴴ := by
  ext b c
  simp only [energyB_apply, Matrix.vecMulVec_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.of_apply, Pi.star_apply, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun y _ => ?_
  ring

lemma energyA_psd (Λ : Matrix d d ℂ) (hΛ : Λ.PosSemidef) (X : Matrix (d × d) (d × d) ℂ)
    (hX : X.PosSemidef) : (energyA Λ X).PosSemidef := by
  obtain ⟨r, v, hv⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp hX
  have hsum : ∀ (s : Finset (Fin r)), energyA Λ (∑ k ∈ s, vecMulVec (v k) (star (v k))) =
      ∑ k ∈ s, energyA Λ (vecMulVec (v k) (star (v k))) := by
    intro s
    induction s using Finset.induction_on with
    | empty => ext b c; simp [energyA_apply]
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, energyA_add, ih]
  rw [hv, hsum]
  refine Matrix.posSemidef_sum _ (fun k _ => ?_)
  rw [energyA_rank]
  exact (sq_psd Λ hΛ).conjTranspose_mul_mul_same _

lemma energyB_psd (Λ : Matrix d d ℂ) (hΛ : Λ.PosSemidef) (X : Matrix (d × d) (d × d) ℂ)
    (hX : X.PosSemidef) : (energyB Λ X).PosSemidef := by
  obtain ⟨r, v, hv⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp hX
  have hsum : ∀ (s : Finset (Fin r)), energyB Λ (∑ k ∈ s, vecMulVec (v k) (star (v k))) =
      ∑ k ∈ s, energyB Λ (vecMulVec (v k) (star (v k))) := by
    intro s
    induction s using Finset.induction_on with
    | empty => ext b c; simp [energyB_apply]
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, energyB_add, ih]
  rw [hv, hsum]
  refine Matrix.posSemidef_sum _ (fun k _ => ?_)
  rw [energyB_rank]
  exact ((sq_psd _ (conjM_psd Λ hΛ)).transpose).mul_mul_conjTranspose_same _

lemma trace_self_mul (Λ : Matrix d d ℂ) (hΛh : Λᴴ = Λ) :
    (Λ * Λ).trace = ((frobNorm Λ ^ 2 : ℝ) : ℂ) := by
  have h0 : 0 ≤ ∑ i, ∑ j, ‖Λ i j‖ ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by positivity
  rw [frobNorm, Real.sq_sqrt h0]
  conv_lhs => rw [show Λ * Λ = Λ * Λᴴ by rw [hΛh]]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
  push_cast
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  push_cast
  ring

lemma trace_sq_one (Λ : Matrix d d ℂ) (hΛ : Λ.PosSemidef) (hΛF : frobNorm Λ = 1) :
    (Λ * Λ).trace = 1 := by
  rw [trace_self_mul Λ hΛ.1.eq, hΛF]; simp

lemma trace_csq_one (Λ : Matrix d d ℂ) (hΛ : Λ.PosSemidef) (hΛF : frobNorm Λ = 1) :
    (conjM Λ * conjM Λ).trace = 1 := by
  have hc : (conjM Λ * conjM Λ).trace = star (Λ * Λ).trace := by
    simp [conjM, Matrix.trace, Matrix.mul_apply, map_sum]
  rw [hc, trace_sq_one Λ hΛ hΛF, star_one]

lemma energyA_one (Λ : Matrix d d ℂ) (hΛ : Λ.PosSemidef) (hΛF : frobNorm Λ = 1) :
    energyA Λ 1 = 1 := by
  have ht := trace_sq_one Λ hΛ hΛF
  ext b c
  simp only [energyA_apply, Matrix.one_apply, Prod.mk.injEq]
  by_cases hbc : c = b
  · subst hbc
    simp only [and_true, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true,
      if_pos rfl]
    rw [← ht]
    simp [Matrix.trace, Matrix.mul_apply]
  · simp [hbc, Ne.symm hbc]

lemma energyB_one (Λ : Matrix d d ℂ) (hΛ : Λ.PosSemidef) (hΛF : frobNorm Λ = 1) :
    energyB Λ 1 = 1 := by
  have ht := trace_csq_one Λ hΛ hΛF
  ext b c
  simp only [energyB_apply, Matrix.one_apply, Prod.mk.injEq]
  by_cases hbc : b = c
  · subst hbc
    simp only [true_and, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true,
      if_pos rfl]
    rw [← ht]
    simp [Matrix.trace, Matrix.mul_apply]
  · simp [hbc]


lemma energyA_le_one (Λ : Matrix d d ℂ) (hΛ : Λ.PosSemidef) (hΛF : frobNorm Λ = 1)
    (P : Matrix (d × d) (d × d) ℂ) (hPI : (1 - P).PosSemidef) :
    (1 - energyA Λ P).PosSemidef := by
  rw [← energyA_one Λ hΛ hΛF, ← energyA_sub]
  exact energyA_psd Λ hΛ _ hPI

lemma energyB_le_one (Λ : Matrix d d ℂ) (hΛ : Λ.PosSemidef) (hΛF : frobNorm Λ = 1)
    (P : Matrix (d × d) (d × d) ℂ) (hPI : (1 - P).PosSemidef) :
    (1 - energyB Λ P).PosSemidef := by
  rw [← energyB_one Λ hΛ hΛF, ← energyB_sub]
  exact energyB_psd Λ hΛ _ hPI

lemma WB_psd (Λ : Matrix d d ℂ) (hΛ : Λ.PosSemidef) (P : Matrix (d × d) (d × d) ℂ)
    (hP : P.PosSemidef) : ((1 : Matrix d d ℂ) ⊗ₖ (energyB Λ P)ᵀ).PosSemidef :=
  Matrix.PosSemidef.one.kronecker (energyB_psd Λ hΛ P hP).transpose

lemma WB_le (Λ : Matrix d d ℂ) (hΛ : Λ.PosSemidef) (hΛF : frobNorm Λ = 1)
    (P : Matrix (d × d) (d × d) ℂ) (hPI : (1 - P).PosSemidef) :
    (1 - (1 : Matrix d d ℂ) ⊗ₖ (energyB Λ P)ᵀ).PosSemidef := by
  have h : (1 : Matrix (d × d) (d × d) ℂ) - (1 : Matrix d d ℂ) ⊗ₖ (energyB Λ P)ᵀ =
      (1 : Matrix d d ℂ) ⊗ₖ (1 - energyB Λ P)ᵀ := by
    ext ⟨p1, p2⟩ ⟨q1, q2⟩
    simp only [Matrix.sub_apply, Matrix.kroneckerMap_apply, Matrix.transpose_apply, Matrix.one_apply,
      Prod.mk.injEq]
    split_ifs <;> simp_all
  rw [h]
  exact Matrix.PosSemidef.one.kronecker (energyB_le_one Λ hΛ hΛF P hPI).transpose

lemma WA_psd (Λ : Matrix d d ℂ) (hΛ : Λ.PosSemidef) (P : Matrix (d × d) (d × d) ℂ)
    (hP : P.PosSemidef) : (energyA Λ P ⊗ₖ (1 : Matrix d d ℂ)).PosSemidef :=
  (energyA_psd Λ hΛ P hP).kronecker Matrix.PosSemidef.one

lemma WA_le (Λ : Matrix d d ℂ) (hΛ : Λ.PosSemidef) (hΛF : frobNorm Λ = 1)
    (P : Matrix (d × d) (d × d) ℂ) (hPI : (1 - P).PosSemidef) :
    (1 - energyA Λ P ⊗ₖ (1 : Matrix d d ℂ)).PosSemidef := by
  have h : (1 : Matrix (d × d) (d × d) ℂ) - energyA Λ P ⊗ₖ (1 : Matrix d d ℂ) =
      (1 - energyA Λ P) ⊗ₖ (1 : Matrix d d ℂ) := by
    ext ⟨p1, p2⟩ ⟨q1, q2⟩
    simp only [Matrix.sub_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Prod.mk.injEq]
    split_ifs <;> simp_all
  rw [h]
  exact (energyA_le_one Λ hΛ hΛF P hPI).kronecker Matrix.PosSemidef.one

lemma kr_herm (Λ : Matrix d d ℂ) (hΛ : Λ.PosSemidef) :
    (Λ ⊗ₖ conjM Λ)ᴴ = Λ ⊗ₖ conjM Λ := by
  rw [Matrix.conjTranspose_kronecker, hΛ.1.eq, (conjM_psd Λ hΛ).1.eq]

lemma tl_psd (Λ : Matrix d d ℂ) (hΛ : Λ.PosSemidef) (X : Matrix (d × d) (d × d) ℂ)
    (hX : X.PosSemidef) : (tl Λ X).PosSemidef := by
  have h := hX.conjTranspose_mul_mul_same (Λ ⊗ₖ conjM Λ)
  rwa [kr_herm Λ hΛ] at h

lemma tl_trace (Λ : Matrix d d ℂ) (X : Matrix (d × d) (d × d) ℂ) :
    (tl Λ X).trace.re = mass Λ X := by
  rw [tl, Matrix.trace_mul_cycle, Matrix.trace_mul_comm, ← Matrix.mul_kronecker_mul]
  rfl

lemma energy_eq_bil (Λ : Matrix d d ℂ) (P : Matrix (d × d) (d × d) ℂ) :
    energy Λ P = (bil Λ P P).re := rfl

/-- The energy is `2`-Lipschitz in `P` for the `Λ`-norm. -/
lemma energy_lip (Λ : Matrix d d ℂ) (hΛ : Λ.PosSemidef) (hΛF : frobNorm Λ = 1)
    (P P' : Matrix (d × d) (d × d) ℂ) (hP : P.PosSemidef) (hPI : (1 - P).PosSemidef)
    (hP' : P'.PosSemidef) (hP'I : (1 - P').PosSemidef) :
    |energy Λ P - energy Λ P'| ≤ 2 * lamNorm Λ (P - P') := by
  have key : bil Λ P P - bil Λ P' P' = bil Λ (P - P') P + bil Λ P' (P - P') := by
    simp only [bil, energyA_sub, energyB_sub, Matrix.mul_sub, Matrix.sub_mul, Matrix.trace_sub]
    ring
  have h1 : ‖bil Λ (P - P') P‖ ≤ lamNorm Λ (P - P') := by
    rw [bil_eq_B Λ hΛ.1.eq]
    exact trace_dual _ _ (WB_psd Λ hΛ P hP) (WB_le Λ hΛ hΛF P hPI)
  have h2 : ‖bil Λ P' (P - P')‖ ≤ lamNorm Λ (P - P') := by
    rw [bil_eq_A]
    exact trace_dual _ _ (WA_psd Λ hΛ P' hP') (WA_le Λ hΛ hΛF P' hP'I)
  rw [energy_eq_bil, energy_eq_bil, ← Complex.sub_re, key]
  calc |(bil Λ (P - P') P + bil Λ P' (P - P')).re|
      ≤ ‖bil Λ (P - P') P + bil Λ P' (P - P')‖ := Complex.abs_re_le_norm _
    _ ≤ ‖bil Λ (P - P') P‖ + ‖bil Λ P' (P - P')‖ := norm_add_le _ _
    _ ≤ 2 * lamNorm Λ (P - P') := by linarith

/-- Adding a PSD `Y ⪯ I` raises the energy by at most `3 m_Λ(Y)`. -/
lemma energy_add_le (Λ : Matrix d d ℂ) (hΛ : Λ.PosSemidef) (hΛF : frobNorm Λ = 1)
    (X Y : Matrix (d × d) (d × d) ℂ) (hXI : (1 - X).PosSemidef)
    (hY : Y.PosSemidef) (hYI : (1 - Y).PosSemidef) :
    energy Λ (X + Y) ≤ energy Λ X + 3 * mass Λ Y := by
  have key : bil Λ (X + Y) (X + Y) = bil Λ X X + bil Λ X Y + bil Λ Y X + bil Λ Y Y := by
    simp only [bil, energyA_add, energyB_add, Matrix.mul_add, Matrix.add_mul, Matrix.trace_add]
    ring
  have hK := tl_psd Λ hΛ Y hY
  have e1 : (bil Λ X Y).re ≤ mass Λ Y := by
    rw [bil_eq_A, ← tl_trace]
    exact trace_mul_le _ _ hK (WA_le Λ hΛ hΛF X hXI)
  have e2 : (bil Λ Y X).re ≤ mass Λ Y := by
    rw [bil_eq_B Λ hΛ.1.eq, ← tl_trace]
    exact trace_mul_le _ _ hK (WB_le Λ hΛ hΛF X hXI)
  have e3 : (bil Λ Y Y).re ≤ mass Λ Y := by
    rw [bil_eq_B Λ hΛ.1.eq, ← tl_trace]
    exact trace_mul_le _ _ hK (WB_le Λ hΛ hΛF Y hYI)
  rw [energy_eq_bil, energy_eq_bil, key]
  simp only [Complex.add_re]
  linarith

lemma energy_smul (Λ : Matrix d d ℂ) (t : ℝ) (X : Matrix (d × d) (d × d) ℂ) :
    energy Λ ((t : ℂ) • X) = t ^ 2 * energy Λ X := by
  rw [energy_eq_bil, energy_eq_bil]
  have : bil Λ ((t : ℂ) • X) ((t : ℂ) • X) = ((t ^ 2 : ℝ) : ℂ) * bil Λ X X := by
    simp only [bil, energyA_smul, energyB_smul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.trace_smul, smul_eq_mul]
    push_cast; ring
  rw [this, Complex.re_ofReal_mul]

lemma mass_smul (Λ : Matrix d d ℂ) (t : ℝ) (X : Matrix (d × d) (d × d) ℂ) :
    mass Λ ((t : ℂ) • X) = t * mass Λ X := by
  simp only [mass, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]

/-- In dimension one the energy is the square of the mass. -/
lemma energy_card_one (hcard : Fintype.card d = 1) (Λ : Matrix d d ℂ) (hΛ : Λ.PosSemidef)
    (hΛF : frobNorm Λ = 1) (P : Matrix (d × d) (d × d) ℂ) (hPh : Pᴴ = P) :
    energy Λ P = mass Λ P ^ 2 := by
  obtain ⟨i0, hi0⟩ := Fintype.card_eq_one_iff.mp hcard
  have hs : ∀ f : d → ℂ, ∑ i, f i = f i0 := fun f => by
    rw [Fintype.sum_eq_single i0 (fun i hi => absurd (hi0 i) hi)]
  have hsr : ∀ f : d → ℝ, ∑ i, f i = f i0 := fun f => by
    rw [Fintype.sum_eq_single i0 (fun i hi => absurd (hi0 i) hi)]
  have hL : Λ i0 i0 = 1 := by
    have h1 : ‖Λ i0 i0‖ ^ 2 = 1 := by
      have := hΛF
      rw [frobNorm, Real.sqrt_eq_one, hsr, hsr] at this
      exact this
    have h2 : (0 : ℂ) ≤ Λ i0 i0 := hΛ.diag_nonneg
    have hre := (Complex.nonneg_iff.mp h2)
    have hn : ‖Λ i0 i0‖ = (Λ i0 i0).re := by
      rw [Complex.norm_def, Complex.normSq_apply, ← hre.2]
      simp only [mul_zero, add_zero]
      exact Real.sqrt_mul_self hre.1
    apply Complex.ext
    · simp only [Complex.one_re]
      nlinarith [hre.1]
    · simp only [Complex.one_im]; exact hre.2.symm
  have hcL : conjM Λ i0 i0 = 1 := by simp [conjM, hL]
  have hx : (star (P (i0, i0) (i0, i0))) = P (i0, i0) (i0, i0) := by
    have := congrFun (congrFun hPh (i0, i0)) (i0, i0)
    rwa [Matrix.conjTranspose_apply] at this
  have hxim : (P (i0, i0) (i0, i0)).im = 0 := by
    have := congrArg Complex.im hx
    simp at this
    linarith
  unfold energy mass
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fintype.sum_prod_type, hs,
    energyA_apply, energyB_apply, Matrix.kroneckerMap_apply, hL, hcL, mul_one, one_mul]
  rw [sq, Complex.mul_re, hxim]
  ring


/-! ### POVM bookkeeping -/

lemma povm_le_one {q : ℕ} (P : Fin q → Matrix (d × d) (d × d) ℂ) (hP : FuchsVdGraaf.IsPOVM P)
    (i : Fin q) : (1 - P i).PosSemidef := by
  have h : 1 - P i = ∑ k ∈ Finset.univ.erase i, P k := by
    rw [← hP.2, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    abel
  rw [h]
  exact Matrix.posSemidef_sum _ (fun k _ => hP.1 k)

/-- The masses of a POVM sum to one. -/
lemma mass_sum {q : ℕ} (Λ : Matrix d d ℂ) (hΛ : Λ.PosSemidef) (hΛF : frobNorm Λ = 1)
    (P : Fin q → Matrix (d × d) (d × d) ℂ) (hP : FuchsVdGraaf.IsPOVM P) :
    ∑ i, mass Λ (P i) = 1 := by
  simp only [mass]
  rw [← Complex.re_sum, ← Matrix.trace_sum, ← Matrix.sum_mul, hP.2, Matrix.one_mul,
    Matrix.trace_kronecker, trace_sq_one Λ hΛ hΛF, trace_csq_one Λ hΛ hΛF]
  simp

lemma energy_nonneg (Λ : Matrix d d ℂ) (hΛ : Λ.PosSemidef)
    (P : Matrix (d × d) (d × d) ℂ) (hP : P.PosSemidef) : 0 ≤ energy Λ P := by
  obtain ⟨hform, K, M, hdec⟩ := QuantumCycleColoring.FourColor.lemma_4_2 P hP Λ hΛ
  rw [hform K M hdec]
  exact Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun l _ => sq_nonneg _

lemma mass_nonneg (Λ : Matrix d d ℂ) (hΛ : Λ.PosSemidef)
    (P : Matrix (d × d) (d × d) ℂ) (hP : P.PosSemidef) : 0 ≤ mass Λ P := by
  rw [← tl_trace]
  exact (Complex.nonneg_iff.mp (tl_psd Λ hΛ P hP).trace_nonneg).1

/-- Relabelling the outcomes by a transposition. -/
lemma swap_povm (P : Fin 4 → Matrix (d × d) (d × d) ℂ) (hP : FuchsVdGraaf.IsPOVM P) (j : Fin 4) :
    FuchsVdGraaf.IsPOVM (fun i => P (Equiv.swap 0 j i)) :=
  ⟨fun x => hP.1 _, by rw [Equiv.sum_comp (Equiv.swap 0 j) P]; exact hP.2⟩

/-- Reduction to an outcome of mass exactly `1/4` (proof of Theorem 6.5, case 2). -/
lemma adjust (Λ : Matrix d d ℂ) (hΛ : Λ.PosSemidef) (hΛF : frobNorm Λ = 1)
    (Q : Fin 4 → Matrix (d × d) (d × d) ℂ) (hQ : FuchsVdGraaf.IsPOVM Q) (ε : ℝ) (hε : 0 ≤ ε)
    (hm : mass Λ (Q 0) = 1 / 4 + ε) :
    ∃ R : Fin 4 → Matrix (d × d) (d × d) ℂ, FuchsVdGraaf.IsPOVM R ∧ mass Λ (R 0) = 1 / 4 ∧
      energy Λ (R 0) ≤ energy Λ (Q 0) ∧
      ∑ i, energy Λ (R i) ≤ ∑ i, energy Λ (Q i) + 3 * ε := by
  set t : ℝ := (1 / 4) / (1 / 4 + ε) with ht
  have hpos : 0 < 1 / 4 + ε := by linarith
  have ht0 : 0 < t := by positivity
  have ht1 : t ≤ 1 := by rw [ht, div_le_one hpos]; linarith
  have hct : (0 : ℂ) ≤ (t : ℂ) := by exact_mod_cast ht0.le
  have hcs : (0 : ℂ) ≤ ((1 - t : ℝ) : ℂ) := by exact_mod_cast (sub_nonneg.mpr ht1)
  set R : Fin 4 → Matrix (d × d) (d × d) ℂ :=
    ![(t : ℂ) • Q 0, Q 1 + ((1 - t : ℝ) : ℂ) • Q 0, Q 2, Q 3] with hR
  have hR0 : R 0 = (t : ℂ) • Q 0 := rfl
  have hR1 : R 1 = Q 1 + ((1 - t : ℝ) : ℂ) • Q 0 := rfl
  have hR2 : R 2 = Q 2 := rfl
  have hR3 : R 3 = Q 3 := rfl
  have hRp : FuchsVdGraaf.IsPOVM R := by
    refine ⟨fun x => ?_, ?_⟩
    · fin_cases x
      · exact (hQ.1 0).smul hct
      · exact (hQ.1 1).add ((hQ.1 0).smul hcs)
      · exact hQ.1 2
      · exact hQ.1 3
    · rw [Fin.sum_univ_four, hR0, hR1, hR2, hR3, ← hQ.2, Fin.sum_univ_four]
      have : (t : ℂ) • Q 0 + ((1 - t : ℝ) : ℂ) • Q 0 = Q 0 := by
        rw [← add_smul]; push_cast; simp
      rw [show (t : ℂ) • Q 0 + (Q 1 + ((1 - t : ℝ) : ℂ) • Q 0) + Q 2 + Q 3 =
          ((t : ℂ) • Q 0 + ((1 - t : ℝ) : ℂ) • Q 0) + Q 1 + Q 2 + Q 3 by abel, this]
  have hY : (((1 - t : ℝ) : ℂ) • Q 0).PosSemidef := (hQ.1 0).smul hcs
  have hYI : (1 - ((1 - t : ℝ) : ℂ) • Q 0).PosSemidef := by
    have : (1 : Matrix (d × d) (d × d) ℂ) - ((1 - t : ℝ) : ℂ) • Q 0 =
        (1 - Q 0) + (t : ℂ) • Q 0 := by
      push_cast
      rw [sub_smul, one_smul]
      abel
    rw [this]
    exact (povm_le_one Q hQ 0).add ((hQ.1 0).smul hct)
  refine ⟨R, hRp, ?_, ?_, ?_⟩
  · rw [hR0, mass_smul, hm, ht]; field_simp
  · rw [hR0, energy_smul]
    have := energy_nonneg Λ hΛ (Q 0) (hQ.1 0)
    have ht2 : t ^ 2 ≤ 1 := by nlinarith
    nlinarith
  · have h1 := energy_add_le Λ hΛ hΛF (Q 1) (((1 - t : ℝ) : ℂ) • Q 0) (povm_le_one Q hQ 1) hY hYI
    have hmY : mass Λ (((1 - t : ℝ) : ℂ) • Q 0) = ε := by
      rw [mass_smul, hm, ht]; field_simp; ring
    have h0 : energy Λ (R 0) ≤ energy Λ (Q 0) := by
      rw [hR0, energy_smul]
      have := energy_nonneg Λ hΛ (Q 0) (hQ.1 0)
      have ht2 : t ^ 2 ≤ 1 := by nlinarith
      nlinarith
    rw [hmY] at h1
    rw [Fin.sum_univ_four, Fin.sum_univ_four, hR2, hR3, hR1]
    linarith


lemma lamNorm_nonneg (Λ : Matrix d d ℂ) (X : Matrix (d × d) (d × d) ℂ) : 0 ≤ lamNorm Λ X := by
  show 0 ≤ traceNorm _
  unfold traceNorm
  exact Finset.sum_nonneg (fun i _ => Real.sqrt_nonneg _)

lemma frobNorm_nonneg' {m k : Type} [Fintype m] [Fintype k] (X : Matrix m k ℂ) :
    0 ≤ frobNorm X := Real.sqrt_nonneg _

/-- Part (i) of Theorem 6.5, assembled from Lemma 6.3, Theorem 5.6, Lemma 3.7 and Lemma 6.7. -/
theorem part1 : ∃ c : ℝ, 0 < c ∧
    ∀ (d : Type) [Fintype d] [DecidableEq d] (P : Fin 4 → Matrix (d × d) (d × d) ℂ),
      FuchsVdGraaf.IsPOVM P →
      ∀ (Λ : Matrix d d ℂ), Λ.PosSemidef → frobNorm Λ = 1 →
      c ≤ ∑ i, energy Λ (P i) := by
  obtain ⟨K3, hK3, h37⟩ := QuantumCycleColoring.FourColor.lemma_3_7
  obtain ⟨K6, hK6, h56⟩ := QuantumCycleColoring.FourColor.theorem_5_6
  obtain ⟨c7, hc7, h67⟩ := QuantumCycleColoring.FourColor.lemma_6_7
  set M : ℝ := 1 + 27 / 2 + 2 * K6 + 6 * K3 * Real.sqrt K6 + 24 * Real.sqrt K6 with hM
  have hMpos : 0 < M := by positivity
  refine ⟨min (1 / 54) ((c7 / M) ^ 8), by positivity, ?_⟩
  intro d _ _ P hP Λ hΛ hΛF
  have hS0 : 0 ≤ ∑ i, energy Λ (P i) :=
    Finset.sum_nonneg fun i _ => energy_nonneg Λ hΛ (P i) (hP.1 i)
  by_contra hlt
  push_neg at hlt
  have hS54 : ∑ i, energy Λ (P i) < 1 / 54 := lt_of_lt_of_le hlt (min_le_left _ _)
  have hSc : ∑ i, energy Λ (P i) < (c7 / M) ^ 8 := lt_of_lt_of_le hlt (min_le_right _ _)
  have hcard1 : 1 ≤ Fintype.card d := by
    rcases Nat.eq_zero_or_pos (Fintype.card d) with h | h
    · exfalso
      haveI : IsEmpty d := Fintype.card_eq_zero_iff.mp h
      have : frobNorm Λ = 0 := by simp [frobNorm]
      linarith
    · exact h
  rcases Nat.lt_or_ge (Fintype.card d) 2 with hlt2 | hcard
  · -- dimension one: the energy is the square of the mass
    have hc1 : Fintype.card d = 1 := by omega
    have hms := mass_sum Λ hΛ hΛF P hP
    have hE : ∀ i, energy Λ (P i) = mass Λ (P i) ^ 2 := fun i =>
      energy_card_one hc1 Λ hΛ hΛF (P i) (hP.1 i).1.eq
    rw [Finset.sum_congr rfl (fun i _ => hE i)] at hS54
    rw [Fin.sum_univ_four] at hms hS54
    nlinarith [sq_nonneg (mass Λ (P 0) - 1 / 4), sq_nonneg (mass Λ (P 1) - 1 / 4),
      sq_nonneg (mass Λ (P 2) - 1 / 4), sq_nonneg (mass Λ (P 3) - 1 / 4)]
  · set S := ∑ i, energy Λ (P i) with hS
    -- an outcome of mass at least 1/4, moved to position 0
    have hex : ∃ j, 1 / 4 ≤ mass Λ (P j) := by
      by_contra hno
      push_neg at hno
      have := mass_sum Λ hΛ hΛF P hP
      rw [Fin.sum_univ_four] at this
      linarith [hno 0, hno 1, hno 2, hno 3]
    obtain ⟨j, hj⟩ := hex
    set Q : Fin 4 → Matrix (d × d) (d × d) ℂ := fun i => P (Equiv.swap 0 j i) with hQdef
    have hQ : FuchsVdGraaf.IsPOVM Q := swap_povm P hP j
    have hQ0 : Q 0 = P j := by simp [hQdef]
    have hSQ : ∑ i, energy Λ (Q i) = S := by
      rw [hS]; exact Equiv.sum_comp (Equiv.swap 0 j) (fun i => energy Λ (P i))
    set ε := mass Λ (Q 0) - 1 / 4 with hεdef
    have hε : 0 ≤ ε := by rw [hεdef, hQ0]; linarith
    have hmQ : mass Λ (Q 0) = 1 / 4 + ε := by rw [hεdef]; ring
    -- Lemma 6.3 bounds the excess mass
    have h63 := QuantumCycleColoring.FourColor.lemma_6_3 (Q 0) (hQ.1 0) (povm_le_one Q hQ 0)
      Λ hΛ hΛF ε hε hmQ
    have hEQ0 : energy Λ (Q 0) ≤ S := by
      rw [← hSQ]
      exact Finset.single_le_sum (fun i _ => energy_nonneg Λ hΛ (Q i) (hQ.1 i)) (Finset.mem_univ 0)
    have hεS : ε ≤ 9 / 2 * S := by
      rcases le_total (2 * ε / 9) (1 / 54) with h | h
      · rw [min_eq_left h] at h63; linarith
      · rw [min_eq_right h] at h63; linarith
    -- reduction to mass exactly 1/4
    obtain ⟨R, hR, hmR, hER0, hSR⟩ := adjust Λ hΛ hΛF Q hQ ε hε hmQ
    rw [hSQ] at hSR
    have hE00 : 0 ≤ energy Λ (R 0) := energy_nonneg Λ hΛ (R 0) (hR.1 0)
    have hE0S : energy Λ (R 0) ≤ S := le_trans hER0 hEQ0
    -- Theorem 5.6, Lemma 3.7, Lemma 6.7
    obtain ⟨Z, Λ', hZ, hZI, hΛ', hΛ'F, hEZ, hmZ, hdΛ, hdZ⟩ :=
      h56 d hcard (R 0) (hR.1 0) (povm_le_one R hR 0) Λ hΛ hΛF hmR
    obtain ⟨P'', hP'', hP''0, hclose⟩ := h37 d R hR Z hZ hZI Λ hΛ hΛF
    have h7 := h67 d P'' hP'' Λ' hΛ' hΛ'F (by rw [hP''0]; exact hmZ) (by rw [hP''0]; exact hEZ)
    -- transfer back to `(R, Λ)`
    set η := lamNorm Λ (R 0 - Z) with hη
    set w := energy Λ (R 0) ^ ((1 : ℝ) / 4) with hw
    set δ := frobNorm (Λ - Λ') with hδ
    have hw0 : 0 ≤ w := Real.rpow_nonneg hE00 _
    have hη0 : 0 ≤ η := lamNorm_nonneg _ _
    have hδ0 : 0 ≤ δ := frobNorm_nonneg' _
    have h49 : ∀ i, energy Λ' (P'' i) ≤ energy Λ (P'' i) + 6 * δ := by
      intro i
      have := QuantumCycleColoring.FourColor.lemma_4_9 (P'' i) (hP''.1 i) (povm_le_one P'' hP'' i)
        Λ Λ' hΛ hΛ' hΛF hΛ'F
      linarith [neg_abs_le (energy Λ (P'' i) - energy Λ' (P'' i))]
    have hlip : ∀ i, energy Λ (P'' i) ≤ energy Λ (R i) + 2 * lamNorm Λ (R i - P'' i) := by
      intro i
      have := energy_lip Λ hΛ hΛF (R i) (P'' i) (hR.1 i) (povm_le_one R hR i) (hP''.1 i)
        (povm_le_one P'' hP'' i)
      linarith [neg_abs_le (energy Λ (R i) - energy Λ (P'' i))]
    have hd0 : lamNorm Λ (R 0 - P'' 0) = η := by rw [hP''0]
    have hd1 := hclose 1 (by decide)
    have hd2 := hclose 2 (by decide)
    have hd3 := hclose 3 (by decide)
    have hsum : c7 ≤ S + 3 * ε + 2 * (η + 3 * (K3 * Real.sqrt η)) + 24 * δ := by
      have e := h7
      rw [Fin.sum_univ_four] at e hSR
      have := h49 0; have := h49 1; have := h49 2; have := h49 3
      have := hlip 0; have := hlip 1; have := hlip 2; have := hlip 3
      linarith
    -- the scale `u = S^{1/8}`
    set u := S ^ ((1 : ℝ) / 8) with hu
    have hu0 : 0 ≤ u := Real.rpow_nonneg hS0 _
    have hS1 : S ≤ 1 := by linarith
    have hu1 : u ≤ 1 := Real.rpow_le_one hS0 hS1 (by norm_num)
    have hu2 : S ^ ((1 : ℝ) / 4) = u ^ 2 := by
      rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul hS0]; norm_num
    have hu8 : S = u ^ 8 := by
      rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul hS0]; norm_num
    have hSu : S ≤ u := by
      rw [hu8]; exact pow_le_of_le_one hu0 hu1 (by norm_num)
    have hwu : w ≤ u ^ 2 := by
      rw [← hu2]; exact Real.rpow_le_rpow hE00 hE0S (by norm_num)
    have hsq : Real.sqrt (K6 * w) ≤ Real.sqrt K6 * u := by
      calc Real.sqrt (K6 * w) ≤ Real.sqrt (K6 * u ^ 2) :=
            Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hwu hK6.le)
        _ = Real.sqrt K6 * u := by rw [Real.sqrt_mul hK6.le, Real.sqrt_sq hu0]
    have hδu : δ ≤ Real.sqrt K6 * u := by
      have : δ ≤ Real.sqrt (K6 * w) := by
        rw [← Real.sqrt_sq hδ0]; exact Real.sqrt_le_sqrt hdΛ
      linarith
    have hηu : Real.sqrt η ≤ Real.sqrt K6 * u :=
      le_trans (Real.sqrt_le_sqrt hdZ) hsq
    have hηu' : η ≤ K6 * u := by
      have h2 : u ^ 2 ≤ u := by nlinarith
      have h3 : K6 * w ≤ K6 * u :=
        mul_le_mul_of_nonneg_left (le_trans hwu h2) hK6.le
      linarith
    have huc : u < c7 / M := by
      have h := Real.rpow_lt_rpow hS0 hSc (by norm_num : (0 : ℝ) < 1 / 8)
      have hc0 : 0 ≤ c7 / M := by positivity
      rw [show ((c7 / M) ^ 8) ^ ((1 : ℝ) / 8) = c7 / M by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hc0]; norm_num] at h
      exact h
    have hfin : c7 ≤ M * u := by
      have hK3u : K3 * Real.sqrt η ≤ K3 * (Real.sqrt K6 * u) :=
        mul_le_mul_of_nonneg_left hηu hK3.le
      have hMu : M * u = u + 27 / 2 * u + 2 * (K6 * u) + 6 * (K3 * (Real.sqrt K6 * u)) +
          24 * (Real.sqrt K6 * u) := by rw [hM]; ring
      rw [hMu]
      linarith
    have : M * u < c7 := by
      rw [lt_div_iff₀ hMpos] at huc; linarith
    linarith

/-! ### The cycle algorithm (as in the proof of Theorem 6.1) -/

/-- The Born-rule probabilities of a normal-form algorithm are nonnegative. -/
lemma out_nonneg {q : ℕ} (n : ℕ) [NeZero n] (Λ : Matrix d d ℂ)
    (P : Fin q → Matrix (d × d) (d × d) ℂ) (hP : FuchsVdGraaf.IsPOVM P) (c : ZMod n → Fin q) :
    0 ≤ outputProb n (vecConjState Λ) P c := by
  have hdec : ∀ k, ∃ (m : ℕ) (v : Fin m → (d × d → ℂ)),
      P k = ∑ r, vecMulVec (v r) (star (v r)) :=
    fun k => Matrix.posSemidef_iff_eq_sum_vecMulVec.mp (hP.1 k)
  choose m v hv using hdec
  set Ψ : d × d → ℂ := vecM (conjM Λ) with hΨ
  -- expand the product of POVM entries
  have hprod : ∀ x y : ZMod n → d × d,
      (∏ j : ZMod n, P (c j) ((x (j - 1)).2, (x j).1) ((y (j - 1)).2, (y j).1)) =
        ∑ ρ : (j : ZMod n) → Fin (m (c j)),
          (∏ j : ZMod n, v (c j) (ρ j) ((x (j - 1)).2, (x j).1)) *
            star (∏ j : ZMod n, v (c j) (ρ j) ((y (j - 1)).2, (y j).1)) := by
    intro x y
    have h1 : ∀ j : ZMod n, P (c j) ((x (j - 1)).2, (x j).1) ((y (j - 1)).2, (y j).1) =
        ∑ r : Fin (m (c j)), v (c j) r ((x (j - 1)).2, (x j).1) *
          star (v (c j) r ((y (j - 1)).2, (y j).1)) := by
      intro j
      rw [hv (c j)]
      simp [Matrix.sum_apply, Matrix.vecMulVec_apply]
    simp only [h1]
    rw [Finset.prod_univ_sum]
    simp only [Fintype.piFinset_univ, star_prod, ← Finset.prod_mul_distrib]
  have hstate : ∀ x y : ZMod n → d × d, (∏ j : ZMod n, vecConjState Λ (y j) (x j)) =
      (∏ j, Ψ (y j)) * star (∏ j, Ψ (x j)) := by
    intro x y
    simp only [vecConjState, ketBra, Matrix.vecMulVec_apply, Pi.star_apply, star_prod,
      Finset.prod_mul_distrib, hΨ]
  set A : ((j : ZMod n) → Fin (m (c j))) → (ZMod n → d × d) → ℂ :=
    fun ρ x => ∏ j : ZMod n, v (c j) (ρ j) ((x (j - 1)).2, (x j).1) with hA
  set Φ : (ZMod n → d × d) → ℂ := fun x => ∏ j, Ψ (x j) with hΦ
  have key : (∑ x : ZMod n → d × d, ∑ y : ZMod n → d × d,
      (∑ ρ : (j : ZMod n) → Fin (m (c j)), A ρ x * star (A ρ y)) * (Φ y * star (Φ x))) =
      ∑ ρ : (j : ZMod n) → Fin (m (c j)),
        (∑ x : ZMod n → d × d, A ρ x * star (Φ x)) *
          star (∑ y : ZMod n → d × d, A ρ y * star (Φ y)) := by
    calc (∑ x : ZMod n → d × d, ∑ y : ZMod n → d × d,
          (∑ ρ : (j : ZMod n) → Fin (m (c j)), A ρ x * star (A ρ y)) * (Φ y * star (Φ x)))
        = ∑ x : ZMod n → d × d, ∑ y : ZMod n → d × d, ∑ ρ : (j : ZMod n) → Fin (m (c j)),
            A ρ x * star (A ρ y) * (Φ y * star (Φ x)) := by simp only [Finset.sum_mul]
      _ = ∑ x : ZMod n → d × d, ∑ ρ : (j : ZMod n) → Fin (m (c j)), ∑ y : ZMod n → d × d,
            A ρ x * star (A ρ y) * (Φ y * star (Φ x)) :=
          Finset.sum_congr rfl (fun x _ => Finset.sum_comm)
      _ = ∑ ρ : (j : ZMod n) → Fin (m (c j)), ∑ x : ZMod n → d × d, ∑ y : ZMod n → d × d,
            A ρ x * star (A ρ y) * (Φ y * star (Φ x)) := Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl (fun ρ _ => ?_)
          rw [star_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl (fun x _ => ?_)
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun y _ => ?_)
          simp only [star_mul', star_star]
          ring
  unfold outputProb
  simp only [hprod, hstate]
  rw [key, Complex.re_sum]
  refine Finset.sum_nonneg fun ρ _ => ?_
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp only [← Complex.ofReal_pow, Complex.ofReal_re]
  positivity


lemma norm_one (Λ : Matrix d d ℂ) (hΛF : frobNorm Λ = 1) :
    ∑ β : d × d, vecM (conjM Λ) β * star (vecM (conjM Λ) β) = 1 := by
  have h : ∑ i, ∑ j, ‖Λ i j‖ ^ 2 = 1 := by
    have h0 : 0 ≤ ∑ i, ∑ j, ‖Λ i j‖ ^ 2 :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by positivity
    have := hΛF
    rw [frobNorm, Real.sqrt_eq_one] at this
    exact this
  have h2 : ∀ β : d × d, vecM (conjM Λ) β * star (vecM (conjM Λ) β) =
      ((‖Λ β.1 β.2‖ ^ 2 : ℝ) : ℂ) := by
    intro β
    simp only [vecM, conjM, Matrix.map_apply, star_star]
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp only [h2, Fintype.sum_prod_type]
  rw [← Complex.ofReal_one, ← h]
  push_cast
  rfl

/-- The Born-rule probabilities of a normal-form algorithm sum to one. -/
lemma out_sum {q : ℕ} (n : ℕ) [NeZero n] (Λ : Matrix d d ℂ) (hΛF : frobNorm Λ = 1)
    (P : Fin q → Matrix (d × d) (d × d) ℂ) (hP : FuchsVdGraaf.IsPOVM P) :
    ∑ c : ZMod n → Fin q, outputProb n (vecConjState Λ) P c = 1 := by
  set Ψ : d × d → ℂ := vecM (conjM Λ) with hΨ
  unfold outputProb
  rw [← Complex.re_sum]
  have h1 : ∀ x y : ZMod n → d × d,
      ∑ c : ZMod n → Fin q, ∏ j : ZMod n, P (c j) ((x (j - 1)).2, (x j).1) ((y (j - 1)).2, (y j).1) =
        if x = y then 1 else 0 := by
    intro x y
    rw [← Fintype.prod_sum (fun j k => P k ((x (j - 1)).2, (x j).1) ((y (j - 1)).2, (y j).1))]
    have h2 : ∀ j : ZMod n, ∑ k, P k ((x (j - 1)).2, (x j).1) ((y (j - 1)).2, (y j).1) =
        if ((x (j - 1)).2, (x j).1) = ((y (j - 1)).2, (y j).1) then 1 else 0 := by
      intro j
      rw [← Matrix.sum_apply, hP.2, Matrix.one_apply]
    simp only [h2]
    rw [Finset.prod_boole]
    congr 1
    apply propext
    constructor
    · intro h
      funext i
      have ha := Prod.mk.inj (h i (Finset.mem_univ _))
      have hb := Prod.mk.inj (h (i + 1) (Finset.mem_univ _))
      rw [show i + 1 - 1 = i by ring] at hb
      exact Prod.ext ha.2 hb.1
    · intro h j _
      rw [h]
  have h3 : ∑ c : ZMod n → Fin q, ∑ x : ZMod n → d × d, ∑ y : ZMod n → d × d,
      (∏ j : ZMod n, P (c j) ((x (j - 1)).2, (x j).1) ((y (j - 1)).2, (y j).1)) *
        ∏ j : ZMod n, vecConjState Λ (y j) (x j) =
      ∑ x : ZMod n → d × d, ∏ j : ZMod n, (Ψ (x j) * star (Ψ (x j))) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, h1, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
      Finset.sum_ite_eq, Finset.mem_univ, if_true]
    refine Finset.prod_congr rfl fun j _ => ?_
    simp [vecConjState, ketBra, Matrix.vecMulVec_apply, hΨ]
  rw [h3, ← Fintype.prod_sum (fun _ β => Ψ β * star (Ψ β)), hΨ]
  rw [show (∏ _j : ZMod n, ∑ β : d × d, vecM (conjM Λ) β * star (vecM (conjM Λ) β)) = 1 by
    simp only [norm_one Λ hΛF, Finset.prod_const_one]]
  simp


/-- The collision probability on an edge is the total energy. -/
lemma collision_sum {q : ℕ} (hq : 2 ≤ q) (n : ℕ) [NeZero n] (hn : 3 ≤ n) (Λ : Matrix d d ℂ)
    (hΛ : Λ.PosSemidef) (hΛF : frobNorm Λ = 1) (P : Fin q → Matrix (d × d) (d × d) ℂ)
    (hP : FuchsVdGraaf.IsPOVM P) (ℓ : ZMod n) :
    ∑ c ∈ Finset.univ.filter (fun c : ZMod n → Fin q => c ℓ = c (ℓ + 1)),
      outputProb n (vecConjState Λ) P c = ∑ i, energy Λ (P i) := by
  rw [← Finset.sum_fiberwise _ (fun c : ZMod n → Fin q => c ℓ)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← QuantumCycleColoring.FourColor.collision_eq_energy q hq Λ hΛ hΛF P hP n hn ℓ i,
    Finset.filter_filter]
  congr 1
  ext c
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h2, h2 ▸ h1.symm⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1.trans h2.symm, h1⟩

lemma proper_le {q : ℕ} (hq : 2 ≤ q) (n : ℕ) [NeZero n] (hn : 3 ≤ n) (Λ : Matrix d d ℂ)
    (hΛ : Λ.PosSemidef) (hΛF : frobNorm Λ = 1) (P : Fin q → Matrix (d × d) (d × d) ℂ)
    (hP : FuchsVdGraaf.IsPOVM P) :
    properColoringProb n (vecConjState Λ) P ≤ 1 - ∑ i, energy Λ (P i) := by
  unfold properColoringProb
  rw [← collision_sum hq n hn Λ hΛ hΛF P hP 0, ← out_sum n Λ hΛF P hP,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun c : ZMod n → Fin q => c 0 = c (0 + 1)),
    add_sub_cancel_left]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro c hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
    exact hc 0
  · intro c _ _
    exact out_nonneg n Λ P hP c

end QuantumCycleColoring.FourColor.T65

open QuantumCycleColoring.FourColor.T65

/-- Theorem 6.5, p.43 (Gur–Li, STOC 2027 #515).
(i) There is a universal `c > 0` such that for every 4-outcome POVM `{P_i}` on `ℂ^d ⊗ ℂ^d` and
every PSD `Λ` with `‖Λ‖_F = 1`, `∑_{i∈[4]} E_Λ(P_i) ≥ c`.
(ii) Consequently one-way one-round anonymous quantum algorithms cannot solve directed-cycle
4-colouring: for every family of such algorithms, one for each cycle length `n ≥ 3` (local
dimensions `a n`, `b n`, state `ρ n`, POVM `P n` all allowed to depend on `n`), the probability that
the `n`-cycle is properly 4-coloured does not tend to `1` as `n → ∞`. -/
theorem solution :
    (∃ c : ℝ, 0 < c ∧
      ∀ (d : Type) [Fintype d] [DecidableEq d] (P : Fin 4 → Matrix (d × d) (d × d) ℂ),
        FuchsVdGraaf.IsPOVM P →
        ∀ (Λ : Matrix d d ℂ), Λ.PosSemidef → frobNorm Λ = 1 →
        c ≤ ∑ i, energy Λ (P i)) ∧
    (∀ (a b : ℕ → Type) [∀ n, Fintype (a n)] [∀ n, DecidableEq (a n)] [∀ n, Fintype (b n)]
        [∀ n, DecidableEq (b n)] (ρ : ∀ n, Matrix (a n × b n) (a n × b n) ℂ)
        (P : ∀ n, Fin 4 → Matrix (b n × a n) (b n × a n) ℂ),
        (∀ n, IsDensityMatrix (ρ n)) → (∀ n, FuchsVdGraaf.IsPOVM (P n)) →
        ¬ Tendsto (fun m : ℕ => properColoringProb (m + 3) (ρ (m + 3)) (P (m + 3)))
          atTop (𝓝 1)) := by
  refine ⟨part1, ?_⟩
  obtain ⟨c, hc, hbound⟩ := part1
  intro a b _ _ _ _ ρ P hρ hP hT
  have hle : ∀ m : ℕ, properColoringProb (m + 3) (ρ (m + 3)) (P (m + 3)) ≤ 1 - c := by
    intro m
    obtain ⟨N, Λ, P', hΛ, hΛF, hP', hlaw⟩ := QuantumCycleColoring.FourColor.normal_form_eq_26 4
      (by norm_num) (a (m + 3)) (b (m + 3)) (ρ (m + 3)) (hρ (m + 3)) (P (m + 3)) (hP (m + 3))
    have h1 : properColoringProb (m + 3) (ρ (m + 3)) (P (m + 3)) =
        properColoringProb (m + 3) (vecConjState Λ) P' := by
      unfold properColoringProb
      exact Finset.sum_congr rfl fun c _ => hlaw (m + 3) (by omega) c
    rw [h1]
    have h2 := proper_le (by norm_num : 2 ≤ 4) (m + 3) (by omega) Λ hΛ hΛF P' hP'
    have h3 := hbound (Fin N) P' hP' Λ hΛ hΛF
    linarith
  have hev := hT.eventually (lt_mem_nhds (show 1 - c < 1 by linarith))
  obtain ⟨m, hm⟩ := hev.exists
  linarith [hle m]
