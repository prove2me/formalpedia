-- Prove2me | solution 1 for DHRUniq.uniqueness_theorem
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-08T19:02:20.773339+00:00
-- url     : https://prove2.me/submissions/a7523b4a-7746-4ca4-9c22-795b1938cad2

import Mathlib
import Definitions.hex_0b.hex_a9.Def_DHRUniq_BipartiteFunctional
import Definitions.hex_fc.hex_ef.Def_DHRUniq_IsUnitVec
import Definitions.hex_90.hex_d4.Def_DHRUniq_P0
import Definitions.hex_ca.hex_70.Def_DHRUniq_P1
import Definitions.hex_a1.hex_ec.Def_DHRUniq_P1prime
import Definitions.hex_af.hex_ad.Def_DHRUniq_P2
import Definitions.hex_e6.hex_e4.Def_DHRUniq_P3
import Definitions.hex_bd.hex_74.Def_DHRUniq_P4
import Definitions.hex_6a.hex_45.Def_DHRUniq_P4prime
import Definitions.hex_22.hex_19.Def_DHRUniq_P5dprime
import Definitions.hex_fc.hex_89.Def_WildeQIT_EntManip_entEntropy
import Definitions.hex_d0.hex_6e.Def_WildeQIT_EntManip_tensorPowVec
import Definitions.hex_7d.hex_4b.Def_ObliviousRSP_pureState
import Theorems.hex_6c.hex_33.Thm_DHRUniq_lemma_10
import Theorems.hex_06.hex_5a.Thm_DHRUniq_lemma_11
import Theorems.hex_07.hex_6c.Thm_DHRUniq_P2_iff_P2prime_and_majorization
import Theorems.hex_0b.hex_6e.Thm_DHRUniq_fannes_inequality
import Theorems.hex_80.hex_76.Thm_DHRUniq_traceNorm_partialTrace_le
import Theorems.hex_9c.hex_19.Thm_DHRUniq_traceNorm_pureState_sub
import Theorems.hex_68.hex_ef.Thm_DHRUniq_concentration_dilution

open Matrix Kronecker Filter Topology Polynomial
open scoped MatrixOrder ComplexOrder
open ObliviousRSP (pureState)
open WildeQIT (IsDensityOperator traceNorm partialTraceRight)
open WildeQIT.QMemory (vonNeumann)
open WildeQIT.EntManip (entEntropy tensorPowVec)
open DHRUniq

/-! ### Part 1: Basic unit vector, pure state, and spectral helpers -/

private lemma isUnitVec_sum_star_mul {ι : Type} [Fintype ι] {v : ι → ℂ} (hv : IsUnitVec v) :
    ∑ x, star (v x) * v x = 1 := by
  have h1 : ∀ x : ι, star (v x) * v x = ((‖v x‖ ^ 2 : ℝ) : ℂ) := by
    intro x
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp_rw [h1, ← Complex.ofReal_sum]
  rw [hv, Complex.ofReal_one]

private lemma isUnitVec_prod {a b : Type} [Fintype a] [Fintype b] {u : a → ℂ} {v : b → ℂ}
    (hu : IsUnitVec u) (hv : IsUnitVec v) : IsUnitVec (fun z : a × b => u z.1 * v z.2) := by
  unfold IsUnitVec
  rw [Fintype.sum_prod_type]
  simp_rw [norm_mul, mul_pow, ← Finset.mul_sum]
  rw [hv]
  simp only [mul_one]
  exact hu

private lemma pureState_isDensityOperator {ι : Type} [Fintype ι] {v : ι → ℂ} (hv : IsUnitVec v) :
    IsDensityOperator (pureState v) := by
  refine ⟨?_, ?_⟩
  · have h : pureState v = (Matrix.of (fun (_ : Unit) (x : ι) => star (v x)))ᴴ *
        Matrix.of (fun (_ : Unit) (x : ι) => star (v x)) := by
      ext x y; simp [pureState, Matrix.vecMulVec_apply, Matrix.mul_apply]
    rw [h]
    exact Matrix.posSemidef_conjTranspose_mul_self _
  · simp only [Matrix.trace, Matrix.diag, pureState, Matrix.vecMulVec_apply, Pi.star_apply]
    have h1 : ∀ x : ι, v x * star (v x) = star (v x) * v x := fun x => mul_comm _ _
    simp_rw [h1]
    exact isUnitVec_sum_star_mul hv

private lemma isUnitVec_tensorPowVec {a b : Type} [Fintype a] [Fintype b]
    {ψ : a × b → ℂ} (hψ : IsUnitVec ψ) (n : ℕ) : IsUnitVec (tensorPowVec ψ n) := by
  unfold IsUnitVec tensorPowVec
  have hnorm : ∀ z : (Fin n → a) × (Fin n → b),
      ‖∏ i : Fin n, ψ (z.1 i, z.2 i)‖ ^ 2 = ∏ i : Fin n, ‖ψ (z.1 i, z.2 i)‖ ^ 2 := by
    intro z; rw [norm_prod, Finset.prod_pow]
  simp_rw [hnorm]
  let eqv : (Fin n → a × b) ≃ (Fin n → a) × (Fin n → b) :=
    { toFun := fun f => (fun i => (f i).1, fun i => (f i).2)
      invFun := fun p i => (p.1 i, p.2 i)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← eqv.sum_comp]
  have hsimp : ∀ f : Fin n → a × b,
      ∏ i : Fin n, ‖ψ ((eqv f).1 i, (eqv f).2 i)‖ ^ 2 = ∏ i : Fin n, ‖ψ (f i)‖ ^ 2 := fun _ => rfl
  simp_rw [hsimp]
  rw [← Fintype.prod_sum (fun (_ : Fin n) (z : a × b) => ‖ψ z‖ ^ 2)]
  simp only [show ∑ z : a × b, ‖ψ z‖ ^ 2 = 1 from hψ, Finset.prod_const_one]

private lemma partialTraceRight_pureState_isDensityOperator {a b : Type} [Fintype a] [Fintype b]
    {ψ : a × b → ℂ} (hψ : IsUnitVec ψ) : IsDensityOperator (partialTraceRight (pureState ψ)) := by
  let M : Matrix a b ℂ := Matrix.of (fun x y => ψ (x, y))
  have hEq : partialTraceRight (pureState ψ) = (Mᴴ)ᴴ * Mᴴ := by
    ext x₁ x₂
    simp [partialTraceRight, pureState, Matrix.vecMulVec_apply, Matrix.mul_apply, M]
  refine ⟨hEq ▸ Matrix.posSemidef_conjTranspose_mul_self Mᴴ, ?_⟩
  simp only [Matrix.trace, Matrix.diag, partialTraceRight, Matrix.of_apply, pureState,
    Matrix.vecMulVec_apply, Pi.star_apply]
  have hprod : ∑ x : a, ∑ y : b, ψ (x, y) * star (ψ (x, y)) =
      ∑ z : a × b, star (ψ z) * ψ z := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => mul_comm _ _
  rw [hprod, isUnitVec_sum_star_mul hψ]

private lemma unitary_conjTranspose_mul {n : Type} [Fintype n] [DecidableEq n]
    (U : Matrix.unitaryGroup n ℂ) : (U : Matrix n n ℂ)ᴴ * (U : Matrix n n ℂ) = 1 := by
  rw [← Matrix.star_eq_conjTranspose]
  exact Matrix.mem_unitaryGroup_iff'.mp U.2

private lemma unitary_mul_conjTranspose {n : Type} [Fintype n] [DecidableEq n]
    (U : Matrix.unitaryGroup n ℂ) : (U : Matrix n n ℂ) * (U : Matrix n n ℂ)ᴴ = 1 := by
  rw [← Matrix.star_eq_conjTranspose]
  exact Matrix.mem_unitaryGroup_iff.mp U.2

private lemma trace_conj_unitary {n : Type} [Fintype n] [DecidableEq n]
    (U : Matrix.unitaryGroup n ℂ) (A : Matrix n n ℂ) :
    ((U : Matrix n n ℂ) * A * (U : Matrix n n ℂ)ᴴ).trace = A.trace := by
  rw [Matrix.trace_mul_cycle, unitary_conjTranspose_mul, Matrix.one_mul]

private lemma spectral_decomp {n : Type} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    A = (hA.eigenvectorUnitary : Matrix n n ℂ) *
      Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)) *
      (hA.eigenvectorUnitary : Matrix n n ℂ)ᴴ := by
  simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
    RCLike.ofReal_eq_complex_ofReal, Function.comp_def] using hA.spectral_theorem

private lemma aeval_conj_diagonal {n : Type} [Fintype n] [DecidableEq n]
    (U : Matrix.unitaryGroup n ℂ) (d : n → ℝ) (p : Polynomial ℝ) :
    Polynomial.aeval ((U : Matrix n n ℂ) * Matrix.diagonal (fun i => (d i : ℂ)) * (U : Matrix n n ℂ)ᴴ) p =
      (U : Matrix n n ℂ) * Matrix.diagonal (fun i => ((p.eval (d i) : ℝ) : ℂ)) * (U : Matrix n n ℂ)ᴴ := by
  let A : Matrix n n ℂ := (U : Matrix n n ℂ) * Matrix.diagonal (fun i => (d i : ℂ)) * (U : Matrix n n ℂ)ᴴ
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, Polynomial.eval_add, Complex.ofReal_add]
    rw [hp, hq, ← Matrix.add_mul, ← Matrix.mul_add]
    congr 2; ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  | monomial k c =>
    have hpow : ∀ m : ℕ, A ^ m =
        (U : Matrix n n ℂ) * Matrix.diagonal (fun i => (((d i) ^ m : ℝ) : ℂ)) * (U : Matrix n n ℂ)ᴴ := by
      intro m
      induction m with
      | zero => simp [Matrix.diagonal_one, unitary_mul_conjTranspose]
      | succ m hm =>
        rw [pow_succ, hm]
        dsimp only [A]
        calc ((U : Matrix n n ℂ) * Matrix.diagonal (fun i => (((d i) ^ m : ℝ) : ℂ)) * (U : Matrix n n ℂ)ᴴ) *
              ((U : Matrix n n ℂ) * Matrix.diagonal (fun i => (d i : ℂ)) * (U : Matrix n n ℂ)ᴴ)
            = (U : Matrix n n ℂ) * (Matrix.diagonal (fun i => (((d i) ^ m : ℝ) : ℂ)) *
                ((U : Matrix n n ℂ)ᴴ * (U : Matrix n n ℂ)) *
                Matrix.diagonal (fun i => (d i : ℂ))) * (U : Matrix n n ℂ)ᴴ := by
              simp only [Matrix.mul_assoc]
          _ = _ := by
              rw [unitary_conjTranspose_mul, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
              congr 2; ext i j
              by_cases hij : i = j
              · subst hij; simp [pow_succ, Complex.ofReal_mul]
              · simp [hij]
    rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul]
    change (c : ℂ) • A ^ k = _
    rw [hpow k, ← Matrix.smul_mul, ← Matrix.mul_smul]
    congr 2; ext i j
    by_cases hij : i = j
    · subst hij; simp [Polynomial.eval_monomial, Complex.ofReal_mul]
    · simp [hij]

private lemma cfc_eval_eq_aeval {n : Type} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : IsSelfAdjoint A) (p : Polynomial ℝ) :
    cfc (fun x => p.eval x) A = Polynomial.aeval A p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    have hcontp : ContinuousOn (fun x => p.eval x) (spectrum ℝ A) := p.continuous.continuousOn
    have hcontq : ContinuousOn (fun x => q.eval x) (spectrum ℝ A) := q.continuous.continuousOn
    simp only [Polynomial.eval_add, map_add]
    rw [cfc_add (hf := hcontp) (hg := hcontq), hp, hq]
  | monomial k c =>
    have h1 : (fun x : ℝ => (Polynomial.monomial k c).eval x) = fun x => c * x ^ k := by
      ext x; simp [Polynomial.eval_monomial]
    rw [h1, cfc_const_mul c (fun x : ℝ => x ^ k) A (hf := (continuous_pow k).continuousOn),
      cfc_pow_id (R := ℝ) A k, Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one,
      Matrix.smul_mul, Matrix.one_mul]

private lemma cfc_conj_diagonal {n : Type} [Fintype n] [DecidableEq n]
    (U : Matrix.unitaryGroup n ℂ) (d : n → ℝ) (f : ℝ → ℝ) :
    cfc f ((U : Matrix n n ℂ) * Matrix.diagonal (fun i => (d i : ℂ)) * (U : Matrix n n ℂ)ᴴ) =
      (U : Matrix n n ℂ) * Matrix.diagonal (fun i => (f (d i) : ℂ)) * (U : Matrix n n ℂ)ᴴ := by
  let A : Matrix n n ℂ := (U : Matrix n n ℂ) * Matrix.diagonal (fun i => (d i : ℂ)) * (U : Matrix n n ℂ)ᴴ
  have hA_sa : IsSelfAdjoint A := by
    rw [IsSelfAdjoint, Matrix.star_eq_conjTranspose]
    dsimp only [A]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.diagonal_conjTranspose]
    simp only [Matrix.mul_assoc]
    congr 2; ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  have hspec : spectrum ℝ A ⊆ Set.range d := by
    intro x hx
    rw [spectrum.mem_iff] at hx
    by_contra hnot
    apply hx
    have hne : ∀ i, (x : ℂ) - (d i : ℂ) ≠ 0 := by
      intro i h0; apply hnot
      exact ⟨i, Complex.ofReal_injective (sub_eq_zero.mp h0).symm⟩
    have halg : algebraMap ℝ (Matrix n n ℂ) x - A =
        (U : Matrix n n ℂ) * Matrix.diagonal (fun i => (x : ℂ) - (d i : ℂ)) * (U : Matrix n n ℂ)ᴴ := by
      have h1 : algebraMap ℝ (Matrix n n ℂ) x =
          (U : Matrix n n ℂ) * Matrix.diagonal (fun _ : n => (x : ℂ)) * (U : Matrix n n ℂ)ᴴ := by
        have hdiag : Matrix.diagonal (fun _ : n => (x : ℂ)) = (x : ℂ) • (1 : Matrix n n ℂ) := by
          ext i j; by_cases hij : i = j <;> simp [hij]
        rw [hdiag, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, unitary_mul_conjTranspose,
          Algebra.algebraMap_eq_smul_one]
        rfl
      rw [h1]
      dsimp only [A]
      rw [← Matrix.sub_mul, ← Matrix.mul_sub]
      congr 2; ext i j
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    refine isUnit_iff_exists_inv.mpr ⟨(U : Matrix n n ℂ) *
      Matrix.diagonal (fun i => ((x : ℂ) - (d i : ℂ))⁻¹) * (U : Matrix n n ℂ)ᴴ, ?_⟩
    rw [halg]
    calc _ = (U : Matrix n n ℂ) * (Matrix.diagonal (fun i => (x : ℂ) - (d i : ℂ)) *
          ((U : Matrix n n ℂ)ᴴ * (U : Matrix n n ℂ)) *
          Matrix.diagonal (fun i => ((x : ℂ) - (d i : ℂ))⁻¹)) * (U : Matrix n n ℂ)ᴴ := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by
          rw [unitary_conjTranspose_mul, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
          have h1 : Matrix.diagonal (fun i => ((x : ℂ) - (d i : ℂ)) * ((x : ℂ) - (d i : ℂ))⁻¹) = 1 := by
            ext i j
            by_cases hij : i = j
            · subst hij; simp [mul_inv_cancel₀ (hne i)]
            · simp [hij]
          rw [h1, Matrix.mul_one, unitary_mul_conjTranspose]
  let s : Finset ℝ := Finset.univ.image d
  let p : Polynomial ℝ :=
    ∑ x ∈ s, Polynomial.C (f x) *
      ∏ y ∈ s.erase x, Polynomial.C ((x - y)⁻¹) * (Polynomial.X - Polynomial.C y)
  have hp_eq : ∀ x ∈ s, p.eval x = f x := by
    intro x hx
    dsimp only [p]
    rw [Polynomial.eval_finsetSum, Finset.sum_eq_single x]
    · rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
      have hprod : ∏ y ∈ s.erase x, (Polynomial.C (x - y)⁻¹ * (Polynomial.X - Polynomial.C y)).eval x = 1 := by
        refine Finset.prod_eq_one fun y hy => ?_
        have hxy : x - y ≠ 0 := sub_ne_zero.mpr (Ne.symm (Finset.mem_erase.mp hy).1)
        simp [inv_mul_cancel₀ hxy]
      rw [hprod, mul_one]
    · intro z hz hzx
      rw [Polynomial.eval_mul, Polynomial.eval_prod]
      have hx_mem : x ∈ s.erase z := Finset.mem_erase.mpr ⟨Ne.symm hzx, hx⟩
      have h0 : ∏ y ∈ s.erase z, (Polynomial.C (z - y)⁻¹ * (Polynomial.X - Polynomial.C y)).eval x = 0 :=
        Finset.prod_eq_zero hx_mem (by simp)
      rw [h0, mul_zero]
    · intro hnot; exact absurd hx hnot
  have hcongr : Set.EqOn f (fun x => p.eval x) (spectrum ℝ A) := by
    intro x hx
    obtain ⟨i, rfl⟩ := hspec hx
    exact (hp_eq (d i) (Finset.mem_image_of_mem d (Finset.mem_univ i))).symm
  have hcfc : cfc f A = cfc (fun x => p.eval x) A := cfc_congr hcongr
  rw [show ((U : Matrix n n ℂ) * Matrix.diagonal (fun i => (d i : ℂ)) * (U : Matrix n n ℂ)ᴴ) = A from rfl,
    hcfc, cfc_eval_eq_aeval hA_sa p, aeval_conj_diagonal]
  congr 2; ext i j
  by_cases hij : i = j
  · subst hij; simp [hp_eq (d i) (Finset.mem_image_of_mem d (Finset.mem_univ i))]
  · simp [hij]

private lemma vonNeumann_eq_sum_eigenvalues {n : Type} [Fintype n] [DecidableEq n]
    {ρ : Matrix n n ℂ} (hH : ρ.IsHermitian) :
    vonNeumann ρ = - ∑ i : n, hH.eigenvalues i * Real.logb 2 (hH.eigenvalues i) := by
  let U := hH.eigenvectorUnitary
  let d := hH.eigenvalues
  have hspec : ρ = (U : Matrix n n ℂ) * Matrix.diagonal (fun i => (d i : ℂ)) * (U : Matrix n n ℂ)ᴴ :=
    spectral_decomp hH
  unfold vonNeumann
  conv_lhs => rw [hspec]
  rw [cfc_conj_diagonal]
  have hmul : ((U : Matrix n n ℂ) * Matrix.diagonal (fun i => (d i : ℂ)) * (U : Matrix n n ℂ)ᴴ) *
      ((U : Matrix n n ℂ) * Matrix.diagonal (fun i => (Real.logb 2 (d i) : ℂ)) * (U : Matrix n n ℂ)ᴴ) =
      (U : Matrix n n ℂ) * Matrix.diagonal (fun i => ((d i * Real.logb 2 (d i) : ℝ) : ℂ)) *
        (U : Matrix n n ℂ)ᴴ := by
    calc _ = (U : Matrix n n ℂ) * (Matrix.diagonal (fun i => (d i : ℂ)) *
          ((U : Matrix n n ℂ)ᴴ * (U : Matrix n n ℂ)) *
          Matrix.diagonal (fun i => (Real.logb 2 (d i) : ℂ))) * (U : Matrix n n ℂ)ᴴ := by
          simp only [Matrix.mul_assoc]
      _ = _ := by
          rw [unitary_conjTranspose_mul, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
          congr 2; ext i j
          by_cases hij : i = j
          · subst hij; simp [Complex.ofReal_mul]
          · simp [hij]
  rw [hmul, trace_conj_unitary, Matrix.trace_diagonal]
  simp only [Complex.re_sum, Complex.ofReal_re]
  rfl

/-! ### Part 2: Characteristic polynomial, Schmidt coefficients, and Schur-concavity -/

private lemma charpoly_diagonal_eq {n : Type} [Fintype n] [DecidableEq n] (d : n → ℂ) :
    (Matrix.diagonal d).charpoly = ∏ i : n, (Polynomial.X - Polynomial.C (d i)) := by
  unfold Matrix.charpoly Matrix.charmatrix
  have hdiag : Matrix.scalar n Polynomial.X - Polynomial.C.mapMatrix (Matrix.diagonal d) =
      Matrix.diagonal (fun i => Polynomial.X - Polynomial.C (d i)) := by
    apply Matrix.ext; intro i j
    by_cases hij : i = j
    · subst hij; simp [Matrix.scalar_apply, RingHom.mapMatrix_apply]
    · simp [Matrix.scalar_apply, RingHom.mapMatrix_apply, hij]
  rw [hdiag, Matrix.det_diagonal]

private lemma charpoly_roots_re_eq_eigenvalues {n : Type} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hH : A.IsHermitian) :
    A.charpoly.roots.map Complex.re = Finset.univ.val.map hH.eigenvalues := by
  let U := hH.eigenvectorUnitary
  let D : Matrix n n ℂ := Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ))
  have hcp : A.charpoly = D.charpoly := by
    have hspec : A = (U : Matrix n n ℂ) * D * (U : Matrix n n ℂ)ᴴ := spectral_decomp hH
    conv_lhs => rw [hspec]
    rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, unitary_conjTranspose_mul, Matrix.one_mul]
  rw [hcp, charpoly_diagonal_eq]
  have hne : (∏ i : n, (Polynomial.X - Polynomial.C (hH.eigenvalues i : ℂ))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => Polynomial.X_sub_C_ne_zero _
  rw [Polynomial.roots_prod (fun i => Polynomial.X - Polynomial.C (hH.eigenvalues i : ℂ)) Finset.univ hne]
  have hroots : Finset.univ.val.bind (fun i => (Polynomial.X - Polynomial.C (hH.eigenvalues i : ℂ)).roots) =
      Finset.univ.val.map (fun i => (hH.eigenvalues i : ℂ)) := by
    simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton]
  rw [hroots, Multiset.map_map]
  simp

private lemma schmidtCoeffs_multiset {a b : Type} [Fintype a] [DecidableEq a] [Fintype b]
    (ψ : a × b → ℂ) (hψ : IsUnitVec ψ) :
    let hH := (partialTraceRight_pureState_isDensityOperator hψ).1.isHermitian
    (schmidtCoeffs ψ : Multiset ℝ) = (Finset.univ.val.map hH.eigenvalues).filter (· ≠ 0) := by
  intro hH
  classical
  unfold schmidtCoeffs
  rw [Multiset.sort_eq, charpoly_roots_re_eq_eigenvalues hH]

private lemma schmidtCoeffs_props {a b : Type} [Fintype a] [DecidableEq a] [Fintype b]
    (ψ : a × b → ℂ) (hψ : IsUnitVec ψ) :
    (∀ x ∈ schmidtCoeffs ψ, 0 < x) ∧
    (schmidtCoeffs ψ).sum = 1 ∧
    (schmidtCoeffs ψ).Pairwise (· ≥ ·) ∧
    entEntropy ψ = - ((schmidtCoeffs ψ).map (fun x => x * Real.logb 2 x)).sum := by
  have hρ := partialTraceRight_pureState_isDensityOperator hψ
  have hH := hρ.1.isHermitian
  have hms := schmidtCoeffs_multiset ψ hψ
  dsimp only at hms
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx
    have hx' : x ∈ (schmidtCoeffs ψ : Multiset ℝ) := Multiset.mem_coe.mpr hx
    rw [hms, Multiset.mem_filter, Multiset.mem_map] at hx'
    rcases hx' with ⟨⟨i, _, rfl⟩, hne⟩
    exact lt_of_le_of_ne (hρ.1.eigenvalues_nonneg i) (Ne.symm hne)
  · have hsum_ms : (schmidtCoeffs ψ).sum = ((schmidtCoeffs ψ : Multiset ℝ)).sum := rfl
    rw [hsum_ms, hms]
    have hfilt_sum : ((Finset.univ.val.map hH.eigenvalues).filter (· ≠ 0)).sum =
        (Finset.univ.val.map hH.eigenvalues).sum := by
      conv_rhs => rw [← Multiset.filter_add_not (· ≠ 0) (Finset.univ.val.map hH.eigenvalues), Multiset.sum_add]
      have h0 : ((Finset.univ.val.map hH.eigenvalues).filter (fun x => ¬ x ≠ 0)).sum = 0 := by
        apply Multiset.sum_eq_zero
        intro x hx
        rw [Multiset.mem_filter] at hx
        exact not_not.mp hx.2
      rw [h0, add_zero]
    rw [hfilt_sum]
    have htr := hH.trace_eq_sum_eigenvalues
    rw [hρ.2] at htr
    have hre := congr_arg Complex.re htr
    simp only [Complex.one_re, Complex.re_sum] at hre
    exact hre.symm
  · classical
    unfold schmidtCoeffs
    exact Multiset.pairwise_sort _ (· ≥ ·)
  · unfold entEntropy
    rw [vonNeumann_eq_sum_eigenvalues hH]
    congr 1
    have hmap_sum : ((schmidtCoeffs ψ).map (fun x => x * Real.logb 2 x)).sum =
        ((schmidtCoeffs ψ : Multiset ℝ).map (fun x => x * Real.logb 2 x)).sum := rfl
    rw [hmap_sum, hms]
    have hfilt : (((Finset.univ.val.map hH.eigenvalues).filter (· ≠ 0)).map
        (fun x => x * Real.logb 2 x)).sum =
        ((Finset.univ.val.map hH.eigenvalues).map (fun x => x * Real.logb 2 x)).sum := by
      have hsplit := Multiset.filter_add_not (· ≠ 0) (Finset.univ.val.map hH.eigenvalues)
      conv_rhs => rw [← hsplit, Multiset.map_add, Multiset.sum_add]
      have h0 : (((Finset.univ.val.map hH.eigenvalues).filter (fun x => ¬ x ≠ 0)).map
          (fun x => x * Real.logb 2 x)).sum = 0 := by
        apply Multiset.sum_eq_zero
        intro y hy
        rw [Multiset.mem_map] at hy
        rcases hy with ⟨x, hx, rfl⟩
        rw [Multiset.mem_filter] at hx
        rw [not_not.mp hx.2, zero_mul]
      rw [h0, add_zero]
    rw [hfilt, Multiset.map_map]
    rfl

private lemma shannon_supergrad {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    (- x * Real.logb 2 x) - (- y * Real.logb 2 y) ≤
      (-(Real.log y + 1) / Real.log 2) * (x - y) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [Real.logb, Real.logb]
  have heq : (- x * (Real.log x / Real.log 2)) - (- y * (Real.log y / Real.log 2)) ≤
      (-(Real.log y + 1) / Real.log 2) * (x - y) ↔
      (- x * Real.log x + y * Real.log y) / Real.log 2 ≤
      (-(Real.log y + 1) * (x - y)) / Real.log 2 := by
    constructor <;> intro h <;> linarith [show (- x * (Real.log x / Real.log 2)) - (- y * (Real.log y / Real.log 2)) =
      (- x * Real.log x + y * Real.log y) / Real.log 2 by ring,
      show (-(Real.log y + 1) / Real.log 2) * (x - y) = (-(Real.log y + 1) * (x - y)) / Real.log 2 by ring]
  rw [heq, div_le_div_iff_of_pos_right hlog2]
  by_cases hx0 : x = 0
  · subst hx0; simp; linarith
  · have hxpos : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
    have hlog := Real.log_le_sub_one_of_pos (div_pos hy hxpos)
    rw [Real.log_div (ne_of_gt hy) (ne_of_gt hxpos)] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog (le_of_lt hxpos)
    have h1 : x * (y / x - 1) = y - x := by field_simp [ne_of_gt hxpos]
    rw [h1] at hmul
    linarith

private lemma shannon_schur_concave {q p : List ℝ}
    (hq_pos : ∀ x ∈ q, 0 < x) (hp_pos : ∀ x ∈ p, 0 < x)
    (hq_sum : q.sum = 1) (hp_sum : p.sum = 1)
    (hp_anti : p.Pairwise (· ≥ ·))
    (hmaj : Majorizes q p) :
    - (q.map (fun x => x * Real.logb 2 x)).sum ≤ - (p.map (fun x => x * Real.logb 2 x)).sum := by
  have hlen : q.length ≤ p.length := by
    by_contra hlt
    push Not at hlt
    have htake := hmaj p.length (by simp [le_of_lt hlt])
    rw [List.take_length, hp_sum] at htake
    have hsplit : q = q.take p.length ++ q.drop p.length := (List.take_append_drop p.length q).symm
    have hdrop_ne : q.drop p.length ≠ [] := by
      intro hemp
      have := congr_arg List.length hemp
      simp at this; omega
    obtain ⟨z, zs, hdrop⟩ := List.exists_cons_of_ne_nil hdrop_ne
    have hz_pos : 0 < z := hq_pos z (by rw [hsplit, hdrop]; simp)
    have hzs_nn : 0 ≤ zs.sum := List.sum_nonneg fun x hx => le_of_lt (hq_pos x (by rw [hsplit, hdrop]; simp [hx]))
    have hq_eq : q.sum = (q.take p.length).sum + z + zs.sum := by
      conv_lhs => rw [hsplit, List.sum_append, hdrop, List.sum_cons]
      ring
    linarith
  let M := p.length
  have hM_pos : 0 < M := by
    by_contra h0; push Not at h0
    have : p = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero h0)
    subst this; simp at hp_sum
  let pf : Fin M → ℝ := fun i => p[i.val]
  let qf : Fin M → ℝ := fun i => if h : i.val < q.length then q[i.val] else 0
  have hpf_pos : ∀ i : Fin M, 0 < pf i := fun i => hp_pos _ (List.getElem_mem i.isLt)
  have hqf_nn : ∀ i : Fin M, 0 ≤ qf i := fun i => by
    simp only [qf]; split_ifs with h
    · exact le_of_lt (hq_pos _ (List.getElem_mem h))
    · exact le_refl 0
  have hpf_anti : Antitone pf := by
    intro i j hij
    by_cases hEq : i = j
    · subst hEq; exact le_refl _
    · have hlt : i.val < j.val := lt_of_le_of_ne hij (fun h => hEq (Fin.ext h))
      exact List.pairwise_iff_getElem.mp hp_anti i.val j.val i.isLt j.isLt hlt
  let c : Fin M → ℝ := fun i => -(Real.log (pf i) + 1) / Real.log 2
  have hc_mono : Monotone c := by
    intro i j hij
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    simp only [c]
    apply div_le_div_of_nonneg_right _ (le_of_lt hlog2)
    have hlog_le : Real.log (pf j) ≤ Real.log (pf i) :=
      Real.log_le_log (hpf_pos j) (hpf_anti hij)
    linarith
  have htake_p : ∀ k ≤ M, (p.take k).sum = ∑ i : Fin M, if i.val < k then pf i else 0 := by
    intro k hk
    have hp_ofFn : p = List.ofFn pf := by
      apply List.ext_getElem
      · simp [M]
      · intro i h1 h2; simp [pf]
    conv_lhs => rw [hp_ofFn]
    have htake : (List.ofFn pf).take k = List.ofFn (fun i : Fin k => pf ⟨i.val, lt_of_lt_of_le i.isLt hk⟩) := by
      apply List.ext_getElem
      · simp [Nat.min_eq_left hk]
      · intro i h1 h2; simp
    rw [htake, List.sum_ofFn, ← Finset.sum_filter]
    let f_emb : Fin k ↪ Fin M :=
      ⟨fun i => ⟨i.val, lt_of_lt_of_le i.isLt hk⟩, fun a b h => Fin.ext (by simpa using h)⟩
    have hfilt : Finset.univ.filter (fun i : Fin M => i.val < k) = Finset.univ.map f_emb := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, f_emb]
      exact ⟨fun hi => ⟨⟨i.val, hi⟩, Fin.ext rfl⟩, fun ⟨j, hj⟩ => hj ▸ j.isLt⟩
    rw [hfilt, Finset.sum_map]
    rfl
  have htake_q : ∀ k ≤ M, (q.take k).sum = ∑ i : Fin M, if i.val < k then qf i else 0 := by
    intro k hk
    let m := min k q.length
    have hm_le_q : m ≤ q.length := min_le_right _ _
    have hm_le_k : m ≤ k := min_le_left _ _
    have hm_le_M : m ≤ M := le_trans hm_le_q hlen
    have hq_take : (q.take k).sum = ∑ i : Fin m, q[i.val]'(lt_of_lt_of_le i.isLt hm_le_q) := by
      have h1 : q.take k = List.ofFn (fun i : Fin m => q[i.val]'(lt_of_lt_of_le i.isLt hm_le_q)) := by
        apply List.ext_getElem
        · simp [m]
        · intro i h1 h2; simp
      rw [h1, List.sum_ofFn]
    rw [hq_take]
    have hsplit : ∑ i : Fin M, (if i.val < k then qf i else 0) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin M => i.val < m), qf i := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [qf]
      by_cases h1 : i.val < k <;> by_cases h2 : i.val < q.length
      · have hm : i.val < m := lt_min h1 h2
        simp [h1, h2, hm]
      · have hm : ¬ i.val < m := fun h => h2 (lt_of_lt_of_le h hm_le_q)
        simp [h1, h2, hm]
      · have hm : ¬ i.val < m := fun h => h1 (lt_of_lt_of_le h hm_le_k)
        simp [h1, hm]
      · have hm : ¬ i.val < m := fun h => h1 (lt_of_lt_of_le h hm_le_k)
        simp [h1, hm]
    rw [hsplit]
    let f_emb : Fin m ↪ Fin M :=
      ⟨fun i => ⟨i.val, lt_of_lt_of_le i.isLt hm_le_M⟩, fun a b h => Fin.ext (by simpa using h)⟩
    have hfilt : Finset.univ.filter (fun i : Fin M => i.val < m) = Finset.univ.map f_emb := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, f_emb]
      exact ⟨fun hi => ⟨⟨i.val, hi⟩, Fin.ext rfl⟩, fun ⟨j, hj⟩ => hj ▸ j.isLt⟩
    rw [hfilt, Finset.sum_map]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hval : (f_emb i).val = i.val := rfl
    have hlt : i.val < q.length := lt_of_lt_of_le i.isLt hm_le_q
    simp only [qf, hval, dif_pos hlt]
  let D : ℕ → ℝ := fun k => ∑ i : Fin M, if i.val < k then (qf i - pf i) else 0
  have hD_nn : ∀ k ≤ M, 0 ≤ D k := by
    intro k hk
    have hDeq : D k = (q.take k).sum - (p.take k).sum := by
      simp only [D, htake_q k hk, htake_p k hk, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => by split_ifs <;> ring
    rw [hDeq, sub_nonneg]
    by_cases hkq : k ≤ q.length
    · exact hmaj k (le_min hk hkq)
    · push Not at hkq
      rw [List.take_of_length_le (le_of_lt hkq), hq_sum]
      calc (p.take k).sum ≤ (p.take k).sum + (p.drop k).sum := by
            have : 0 ≤ (p.drop k).sum := List.sum_nonneg fun x hx =>
              le_of_lt (hp_pos x (List.mem_of_mem_drop hx))
            linarith
        _ = p.sum := by rw [← List.sum_append, List.take_append_drop]
        _ = 1 := hp_sum
  have hD0 : D 0 = 0 := by simp [D]
  have hDM : D M = 0 := by
    have hDeq : D M = (q.take M).sum - (p.take M).sum := by
      simp only [D, htake_q M (le_refl M), htake_p M (le_refl M), ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => by split_ifs <;> ring
    rw [hDeq, List.take_of_length_le hlen, List.take_of_length_le (le_refl M), hq_sum, hp_sum, sub_self]
  have hD_step : ∀ i : Fin M, qf i - pf i = D (i.val + 1) - D i.val := by
    intro i
    simp only [D, ← Finset.sum_sub_distrib]
    have hterm : ∀ j : Fin M, (if j.val < i.val + 1 then qf j - pf j else 0) -
        (if j.val < i.val then qf j - pf j else 0) = if j = i then qf i - pf i else 0 := by
      intro j
      by_cases hj : j = i
      · subst hj; simp
      · have hne : j.val ≠ i.val := fun h => hj (Fin.ext h)
        by_cases hlt : j.val < i.val
        · have hlt1 : j.val < i.val + 1 := Nat.lt_succ_of_lt hlt
          simp [hj, hlt, hlt1]
        · have hlt1 : ¬ j.val < i.val + 1 := by omega
          simp [hj, hlt, hlt1]
    simp_rw [hterm]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have habel : ∑ i : Fin M, c i * (qf i - pf i) ≤ 0 := by
    have hsum_eq : ∑ i : Fin M, c i * (qf i - pf i) =
        c ⟨M - 1, Nat.sub_lt hM_pos zero_lt_one⟩ * D M - c ⟨0, hM_pos⟩ * D 0 +
          ∑ k : Fin (M - 1), (c ⟨k.val, by omega⟩ - c ⟨k.val + 1, by omega⟩) * D (k.val + 1) := by
      have h1 : ∑ i : Fin M, c i * (qf i - pf i) =
          (∑ i : Fin M, c i * D (i.val + 1)) - (∑ i : Fin M, c i * D i.val) := by
        simp_rw [hD_step, mul_sub, Finset.sum_sub_distrib]
      rw [h1]
      have hsplit1 : ∑ i : Fin M, c i * D (i.val + 1) =
          c ⟨M - 1, Nat.sub_lt hM_pos zero_lt_one⟩ * D M +
            ∑ k : Fin (M - 1), c ⟨k.val, by omega⟩ * D (k.val + 1) := by
        have hM1 : M - 1 + 1 = M := Nat.sub_add_cancel hM_pos
        let eqv : Fin M ≃ Option (Fin (M - 1)) :=
          { toFun := fun i => if h : i.val < M - 1 then some ⟨i.val, h⟩ else none
            invFun := fun o => match o with
              | none => ⟨M - 1, Nat.sub_lt hM_pos zero_lt_one⟩
              | some k => ⟨k.val, by omega⟩
            left_inv := fun i => by
              have hi := i.isLt
              by_cases h : i.val < M - 1
              · simp [h]
              · simp only [h, ↓reduceDIte]; exact Fin.ext (by dsimp; omega)
            right_inv := fun o => by
              cases o with
              | none => simp
              | some k => simp [k.isLt] }
        rw [← eqv.symm.sum_comp, Fintype.sum_option]
        simp only [eqv, Equiv.coe_fn_symm_mk, hM1]
      have hsplit2 : ∑ i : Fin M, c i * D i.val =
          c ⟨0, hM_pos⟩ * D 0 +
            ∑ k : Fin (M - 1), c ⟨k.val + 1, by omega⟩ * D (k.val + 1) := by
        let eqv : Fin M ≃ Option (Fin (M - 1)) :=
          { toFun := fun i => if h : 0 < i.val then some ⟨i.val - 1, by omega⟩ else none
            invFun := fun o => match o with
              | none => ⟨0, hM_pos⟩
              | some k => ⟨k.val + 1, by omega⟩
            left_inv := fun i => by
              have hi := i.isLt
              by_cases h : 0 < i.val
              · simp only [h, ↓reduceDIte]; exact Fin.ext (by dsimp; omega)
              · simp only [h, ↓reduceDIte]; exact Fin.ext (by dsimp; omega)
            right_inv := fun o => by
              cases o with
              | none => simp
              | some k => simp }
        rw [← eqv.symm.sum_comp, Fintype.sum_option]
        simp only [eqv, Equiv.coe_fn_symm_mk]
      rw [hsplit1, hsplit2]
      have hsub_sum : (∑ k : Fin (M - 1), c ⟨k.val, by omega⟩ * D (k.val + 1)) -
          (∑ k : Fin (M - 1), c ⟨k.val + 1, by omega⟩ * D (k.val + 1)) =
          ∑ k : Fin (M - 1), (c ⟨k.val, by omega⟩ - c ⟨k.val + 1, by omega⟩) * D (k.val + 1) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ => by ring
      linarith
    rw [hsum_eq, hDM, hD0, mul_zero, mul_zero, sub_zero, zero_add]
    refine Finset.sum_nonpos fun k _ => ?_
    have hc_le : c ⟨k.val, by omega⟩ ≤ c ⟨k.val + 1, by omega⟩ :=
      hc_mono (show (⟨k.val, by omega⟩ : Fin M) ≤ ⟨k.val + 1, by omega⟩ from Nat.le_succ _)
    have hDk : 0 ≤ D (k.val + 1) := hD_nn (k.val + 1) (by omega)
    nlinarith
  have hdiff : (∑ i : Fin M, (- qf i * Real.logb 2 (qf i))) -
      (∑ i : Fin M, (- pf i * Real.logb 2 (pf i))) ≤ 0 := by
    rw [← Finset.sum_sub_distrib]
    exact le_trans (Finset.sum_le_sum fun i _ => shannon_supergrad (hqf_nn i) (hpf_pos i)) habel
  have hsum_p_ent : - (p.map (fun x => x * Real.logb 2 x)).sum =
      ∑ i : Fin M, (- pf i * Real.logb 2 (pf i)) := by
    have hp_ofFn : p = List.ofFn pf := by
      apply List.ext_getElem
      · simp [M]
      · intro i h1 h2; simp [pf]
    rw [hp_ofFn, List.map_ofFn, List.sum_ofFn, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => by simp [neg_mul]
  have hsum_q_ent : - (q.map (fun x => x * Real.logb 2 x)).sum =
      ∑ i : Fin M, (- qf i * Real.logb 2 (qf i)) := by
    have hsplit : ∑ i : Fin M, (- qf i * Real.logb 2 (qf i)) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin M => i.val < q.length), (- qf i * Real.logb 2 (qf i)) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [qf]; split_ifs <;> simp
    rw [hsplit]
    let f_emb : Fin q.length ↪ Fin M :=
      ⟨fun i => ⟨i.val, lt_of_lt_of_le i.isLt hlen⟩, fun a b h => Fin.ext (by simpa using h)⟩
    have hfilt : Finset.univ.filter (fun i : Fin M => i.val < q.length) = Finset.univ.map f_emb := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, f_emb]
      exact ⟨fun hi => ⟨⟨i.val, hi⟩, Fin.ext rfl⟩, fun ⟨j, hj⟩ => hj ▸ j.isLt⟩
    rw [hfilt, Finset.sum_map]
    have hq_ofFn : q = List.ofFn (fun i : Fin q.length => q[i.val]) := by
      apply List.ext_getElem
      · simp
      · intro i h1 h2; simp
    conv_lhs => rw [hq_ofFn, List.map_ofFn, List.sum_ofFn, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hval : (f_emb i).val = i.val := rfl
    simp only [Function.comp_def, qf, hval, dif_pos i.isLt, neg_mul]
  linarith

/-! ### Part 3: Schmidt decomposition and entropy formula -/

private lemma entEntropy_eq_of_isSchmidtDecomp {ι a b : Type} [Fintype ι] [DecidableEq ι]
    [Fintype a] [DecidableEq a] [Fintype b] {ψ : a × b → ℂ} {p : ι → ℝ}
    {e : ι → a → ℂ} {f : ι → b → ℂ} (hψ : IsUnitVec ψ) (hS : IsSchmidtDecomp ψ p e f) :
    entEntropy ψ = - ∑ i : ι, p i * Real.logb 2 (p i) := by
  rcases hS with ⟨hp_nn, he, hf, hψ_eq⟩
  let Emat : Matrix a ι ℂ := Matrix.of (fun x i => (Real.sqrt (p i) : ℂ) * e i x)
  have hEEh : Emat * Ematᴴ = partialTraceRight (pureState ψ) := by
    ext x₁ x₂
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Emat, Matrix.of_apply,
      partialTraceRight, pureState, Matrix.vecMulVec_apply, Pi.star_apply]
    have hRHS : ∑ y : b, ψ (x₁, y) * star (ψ (x₂, y)) =
        ∑ i : ι, ∑ j : ι, ((Real.sqrt (p i) : ℂ) * e i x₁) *
          star ((Real.sqrt (p j) : ℂ) * e j x₂) * ∑ y : b, f i y * star (f j y) := by
      have h1 : ∀ y : b, ψ (x₁, y) * star (ψ (x₂, y)) =
          ∑ i : ι, ∑ j : ι, ((Real.sqrt (p i) : ℂ) * e i x₁) *
            star ((Real.sqrt (p j) : ℂ) * e j x₂) * (f i y * star (f j y)) := by
        intro y
        rw [hψ_eq x₁ y, hψ_eq x₂ y, star_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [star_mul']; ring
      simp_rw [h1]
      trans ∑ i : ι, ∑ y : b, ∑ j : ι,
          ((Real.sqrt (p i) : ℂ) * e i x₁) * star ((Real.sqrt (p j) : ℂ) * e j x₂) *
            (f i y * star (f j y))
      · exact Finset.sum_comm
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => by rw [Finset.mul_sum]
    rw [hRHS]
    have hf' : ∀ i j : ι, ∑ y : b, f i y * star (f j y) = if j = i then 1 else 0 := by
      intro i j
      have hcomm : ∀ y : b, f i y * star (f j y) = star (f j y) * f i y := fun _ => mul_comm _ _
      simp_rw [hcomm]
      exact hf j i
    simp_rw [hf']
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hEhE : Ematᴴ * Emat = Matrix.diagonal (fun i => (p i : ℂ)) := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Emat, Matrix.of_apply,
      Matrix.diagonal_apply, star_mul', Complex.star_def, Complex.conj_ofReal]
    simp only [← Complex.star_def]
    have hpull : ∀ x : a, (Real.sqrt (p i) : ℂ) * star (e i x) * ((Real.sqrt (p j) : ℂ) * e j x) =
        ((Real.sqrt (p i) : ℂ) * (Real.sqrt (p j) : ℂ)) * (star (e i x) * e j x) := fun _ => by ring
    simp_rw [hpull, ← Finset.mul_sum, he i j]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, mul_one, ← Complex.ofReal_mul, Real.mul_self_sqrt (hp_nn i)]
    · simp [hij]
  -- Block matrices on a ⊕ ι give identical nonzero characteristic roots
  let B₁ : Matrix (a ⊕ ι) (a ⊕ ι) ℂ := Matrix.fromBlocks 0 Emat 0 0
  let B₂ : Matrix (a ⊕ ι) (a ⊕ ι) ℂ := Matrix.fromBlocks 0 0 Ematᴴ 0
  have hB12 : B₁ * B₂ = Matrix.fromBlocks (partialTraceRight (pureState ψ)) 0 0 0 := by
    simp [B₁, B₂, Matrix.fromBlocks_multiply, hEEh]
  have hB21 : B₂ * B₁ = Matrix.fromBlocks 0 0 0 (Matrix.diagonal (fun i => (p i : ℂ))) := by
    simp [B₁, B₂, Matrix.fromBlocks_multiply, hEhE]
  have hcp_eq : (Matrix.fromBlocks (partialTraceRight (pureState ψ)) (0 : Matrix a ι ℂ) 0 0).charpoly =
      (Matrix.fromBlocks (0 : Matrix a a ℂ) 0 0 (Matrix.diagonal (fun i => (p i : ℂ)))).charpoly := by
    rw [← hB12, ← hB21]
    exact Matrix.charpoly_mul_comm B₁ B₂
  have hcp_L : (Matrix.fromBlocks (partialTraceRight (pureState ψ)) (0 : Matrix a ι ℂ) 0 0).charpoly =
      (partialTraceRight (pureState ψ)).charpoly * (0 : Matrix ι ι ℂ).charpoly := by
    unfold Matrix.charpoly Matrix.charmatrix
    have hblk : Matrix.scalar (a ⊕ ι) Polynomial.X -
        Polynomial.C.mapMatrix (Matrix.fromBlocks (partialTraceRight (pureState ψ)) (0 : Matrix a ι ℂ) 0 0) =
        Matrix.fromBlocks
          (Matrix.scalar a Polynomial.X - Polynomial.C.mapMatrix (partialTraceRight (pureState ψ)))
          0 0
          (Matrix.scalar ι Polynomial.X - Polynomial.C.mapMatrix (0 : Matrix ι ι ℂ)) := by
      apply Matrix.ext; rintro (x | i) (y | j)
      · by_cases h : x = y
        · subst h; simp [Matrix.scalar_apply, RingHom.mapMatrix_apply]
        · simp [Matrix.scalar_apply, RingHom.mapMatrix_apply, h]
      · simp [Matrix.scalar_apply, RingHom.mapMatrix_apply]
      · simp [Matrix.scalar_apply, RingHom.mapMatrix_apply]
      · by_cases h : i = j
        · subst h; simp [Matrix.scalar_apply, RingHom.mapMatrix_apply]
        · simp [Matrix.scalar_apply, RingHom.mapMatrix_apply, h]
    rw [hblk, Matrix.det_fromBlocks_zero₁₂]
  have hcp_R : (Matrix.fromBlocks (0 : Matrix a a ℂ) 0 0 (Matrix.diagonal (fun i => (p i : ℂ)))).charpoly =
      (0 : Matrix a a ℂ).charpoly * (Matrix.diagonal (fun i => (p i : ℂ))).charpoly := by
    unfold Matrix.charpoly Matrix.charmatrix
    have hblk : Matrix.scalar (a ⊕ ι) Polynomial.X -
        Polynomial.C.mapMatrix (Matrix.fromBlocks (0 : Matrix a a ℂ) 0 0 (Matrix.diagonal (fun i => (p i : ℂ)))) =
        Matrix.fromBlocks
          (Matrix.scalar a Polynomial.X - Polynomial.C.mapMatrix (0 : Matrix a a ℂ))
          0 0
          (Matrix.scalar ι Polynomial.X - Polynomial.C.mapMatrix (Matrix.diagonal (fun i => (p i : ℂ)))) := by
      apply Matrix.ext; rintro (x | i) (y | j)
      · by_cases h : x = y
        · subst h; simp [Matrix.scalar_apply, RingHom.mapMatrix_apply]
        · simp [Matrix.scalar_apply, RingHom.mapMatrix_apply, h]
      · simp [Matrix.scalar_apply, RingHom.mapMatrix_apply]
      · simp [Matrix.scalar_apply, RingHom.mapMatrix_apply]
      · by_cases h : i = j
        · subst h; simp [Matrix.scalar_apply, RingHom.mapMatrix_apply]
        · simp [Matrix.scalar_apply, RingHom.mapMatrix_apply, h]
    rw [hblk, Matrix.det_fromBlocks_zero₁₂]
  rw [hcp_L, hcp_R] at hcp_eq
  have hzero_cp : ∀ (m : Type) [Fintype m] [DecidableEq m],
      (0 : Matrix m m ℂ).charpoly = Polynomial.X ^ Fintype.card m := by
    intro m _ _
    have h0 : (0 : Matrix m m ℂ) = Matrix.diagonal (fun _ : m => (0 : ℂ)) := by
      ext i j; by_cases h : i = j <;> simp [h]
    rw [h0, charpoly_diagonal_eq]
    simp
  rw [hzero_cp ι, hzero_cp a, charpoly_diagonal_eq] at hcp_eq
  have hroots_eq := congr_arg (fun P : Polynomial ℂ => (P.roots.map Complex.re).filter (· ≠ 0)) hcp_eq
  have hne_L : (partialTraceRight (pureState ψ)).charpoly * Polynomial.X ^ Fintype.card ι ≠ 0 :=
    mul_ne_zero (Matrix.charpoly_monic _).ne_zero (pow_ne_zero _ Polynomial.X_ne_zero)
  have hne_R : Polynomial.X ^ Fintype.card a * ∏ i : ι, (Polynomial.X - Polynomial.C (p i : ℂ)) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero)
      (Finset.prod_ne_zero_iff.mpr fun i _ => Polynomial.X_sub_C_ne_zero _)
  rw [Polynomial.roots_mul hne_L, Polynomial.roots_mul hne_R] at hroots_eq
  have hzero_filt : ∀ k : ℕ, ((k • ({0} : Multiset ℂ)).map Complex.re).filter (· ≠ 0) = 0 := by
    intro k
    rw [Multiset.filter_eq_nil]
    intro x hx
    rw [Multiset.mem_map] at hx
    rcases hx with ⟨z, hz, rfl⟩
    rw [Multiset.mem_nsmul] at hz
    simp [Multiset.mem_singleton.mp hz.2]
  simp only [Multiset.map_add, Multiset.filter_add, Polynomial.roots_X_pow, hzero_filt,
    add_zero, zero_add] at hroots_eq
  have hne_prod : (∏ i : ι, (Polynomial.X - Polynomial.C (p i : ℂ))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => Polynomial.X_sub_C_ne_zero _
  rw [Polynomial.roots_prod (fun i => Polynomial.X - Polynomial.C (p i : ℂ)) Finset.univ hne_prod] at hroots_eq
  have hprod_roots : (Finset.univ.val.bind (fun i => (Polynomial.X - Polynomial.C (p i : ℂ)).roots)).map Complex.re =
      Finset.univ.val.map p := by
    simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton, Multiset.map_map]
    simp
  rw [hprod_roots] at hroots_eq
  have hsc : (schmidtCoeffs ψ : Multiset ℝ) = (Finset.univ.val.map p).filter (· ≠ 0) := by
    classical
    unfold schmidtCoeffs
    rw [Multiset.sort_eq, hroots_eq]
  rw [(schmidtCoeffs_props ψ hψ).2.2.2]
  congr 1
  have hmap : ((schmidtCoeffs ψ).map (fun x => x * Real.logb 2 x)).sum =
      ((schmidtCoeffs ψ : Multiset ℝ).map (fun x => x * Real.logb 2 x)).sum := rfl
  rw [hmap, hsc]
  have hfilt : (((Finset.univ.val.map p).filter (· ≠ 0)).map (fun x => x * Real.logb 2 x)).sum =
      ((Finset.univ.val.map p).map (fun x => x * Real.logb 2 x)).sum := by
    have hsplit := Multiset.filter_add_not (· ≠ 0) (Finset.univ.val.map p)
    conv_rhs => rw [← hsplit, Multiset.map_add, Multiset.sum_add]
    have h0 : (((Finset.univ.val.map p).filter (fun x => ¬ x ≠ 0)).map (fun x => x * Real.logb 2 x)).sum = 0 := by
      apply Multiset.sum_eq_zero
      intro y hy
      rw [Multiset.mem_map] at hy
      rcases hy with ⟨x, hx, rfl⟩
      rw [Multiset.mem_filter] at hx
      rw [not_not.mp hx.2, zero_mul]
    rw [h0, add_zero]
  rw [hfilt, Multiset.map_map]
  rfl

private lemma exists_schmidtDecomp_pos {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] {ψ : a × b → ℂ} (hψ : IsUnitVec ψ) :
    ∃ (r : ℕ) (q : Fin r → ℝ) (u : Fin r → a → ℂ) (v : Fin r → b → ℂ),
      (∀ k, 0 < q k) ∧ (∑ k, q k = 1) ∧ IsSchmidtDecomp ψ q u v := by
  have hρ := partialTraceRight_pureState_isDensityOperator hψ
  have hH := hρ.1.isHermitian
  let U : Matrix a a ℂ := (hH.eigenvectorUnitary : Matrix a a ℂ)
  let lam : a → ℝ := hH.eigenvalues
  have hUhU : Uᴴ * U = 1 := unitary_conjTranspose_mul hH.eigenvectorUnitary
  have hUUh : U * Uᴴ = 1 := unitary_mul_conjTranspose hH.eigenvectorUnitary
  let w : a → b → ℂ := fun i y => ∑ x : a, star (U x i) * ψ (x, y)
  have hw_inner : ∀ i j : a, ∑ y : b, star (w i y) * w j y = if i = j then (lam i : ℂ) else 0 := by
    intro i j
    have h1 : ∑ y : b, star (w i y) * w j y =
        (Uᴴ * partialTraceRight (pureState ψ) * U) j i := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, partialTraceRight, Matrix.of_apply,
        pureState, Matrix.vecMulVec_apply, Pi.star_apply, w, star_sum, star_mul', star_star]
      trans ∑ x₁ : a, ∑ x₂ : a, ∑ y : b,
          star (U x₂ j) * (ψ (x₂, y) * star (ψ (x₁, y))) * U x₁ i
      · trans ∑ y : b, ∑ x₁ : a, ∑ x₂ : a,
            star (U x₂ j) * (ψ (x₂, y) * star (ψ (x₁, y))) * U x₁ i
        · refine Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun x₁ _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x₂ _ => by ring
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x₁ _ => Finset.sum_comm
      · refine Finset.sum_congr rfl fun x₁ _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun x₂ _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul]
    rw [h1]
    have hspec : partialTraceRight (pureState ψ) = U * Matrix.diagonal (fun k => (lam k : ℂ)) * Uᴴ :=
      spectral_decomp hH
    have hdiag : Uᴴ * partialTraceRight (pureState ψ) * U = Matrix.diagonal (fun k => (lam k : ℂ)) := by
      conv_lhs => rw [hspec]
      calc Uᴴ * (U * Matrix.diagonal (fun k => (lam k : ℂ)) * Uᴴ) * U
        _ = (Uᴴ * U) * Matrix.diagonal (fun k => (lam k : ℂ)) * (Uᴴ * U) := by
              simp only [Matrix.mul_assoc]
        _ = Matrix.diagonal (fun k => (lam k : ℂ)) := by rw [hUhU, Matrix.one_mul, Matrix.mul_one]
    rw [hdiag, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Ne.symm hij]
  let Spos : Finset a := Finset.univ.filter (fun i : a => 0 < lam i)
  let r := Spos.card
  let eqv : Fin r ≃ { i : a // i ∈ Spos } := (Fintype.equivFinOfCardEq (Fintype.card_coe Spos)).symm
  let q : Fin r → ℝ := fun k => lam (eqv k).1
  let u : Fin r → a → ℂ := fun k x => U x (eqv k).1
  let v : Fin r → b → ℂ := fun k y => (((Real.sqrt (q k))⁻¹ : ℝ) : ℂ) * w (eqv k).1 y
  have hq_pos : ∀ k : Fin r, 0 < q k := fun k => (Finset.mem_filter.mp (eqv k).2).2
  refine ⟨r, q, u, v, hq_pos, ?_, fun k => le_of_lt (hq_pos k), ?_, ?_, ?_⟩
  · have htr := hH.trace_eq_sum_eigenvalues
    rw [hρ.2] at htr
    have hre := congr_arg Complex.re htr
    simp only [Complex.one_re, Complex.re_sum] at hre
    have hsum_pos : ∑ k : Fin r, q k = ∑ i ∈ Spos, lam i := by
      rw [← Finset.sum_coe_sort Spos lam, ← eqv.sum_comp]
    rw [hsum_pos]
    have hsplit : ∑ i : a, lam i = ∑ i ∈ Spos, lam i := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : 0 < lam i
      · simp [hi]
      · have h0 : lam i = 0 := le_antisymm (not_lt.mp hi) (hρ.1.eigenvalues_nonneg i)
        simp [h0]
    rw [← hsplit]
    exact hre.symm
  · intro i j
    have h := congr_fun (congr_fun hUhU (eqv i).1) (eqv j).1
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at h
    have hiff : (eqv i).1 = (eqv j).1 ↔ i = j := by
      constructor
      · intro h'; exact eqv.injective (Subtype.ext h')
      · intro h'; subst h'; rfl
    simpa [u, hiff] using h
  · intro i j
    simp only [v]
    have hpull : ∀ y : b,
        star ((((Real.sqrt (q i))⁻¹ : ℝ) : ℂ) * w (eqv i).1 y) *
          ((((Real.sqrt (q j))⁻¹ : ℝ) : ℂ) * w (eqv j).1 y) =
        ((((Real.sqrt (q i))⁻¹ * (Real.sqrt (q j))⁻¹ : ℝ) : ℂ)) *
          (star (w (eqv i).1 y) * w (eqv j).1 y) := by
      intro y; simp only [star_mul', Complex.star_def, Complex.conj_ofReal, Complex.ofReal_mul]; ring
    simp_rw [hpull, ← Finset.mul_sum, hw_inner (eqv i).1 (eqv j).1]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte]
      change (((Real.sqrt (q i))⁻¹ * (Real.sqrt (q i))⁻¹ : ℝ) : ℂ) * (q i : ℂ) = 1
      rw [← Complex.ofReal_mul]
      norm_cast
      rw [← mul_inv, Real.mul_self_sqrt (le_of_lt (hq_pos i)), inv_mul_cancel₀ (ne_of_gt (hq_pos i))]
    · have hne : (eqv i).1 ≠ (eqv j).1 := fun h => hij (eqv.injective (Subtype.ext h))
      simp [hij, hne]
  · intro x y
    have hexpand : ψ (x, y) = ∑ i : a, U x i * w i y := by
      simp only [w, Finset.mul_sum]
      rw [Finset.sum_comm]
      have hinner : ∀ x' : a, ∑ i : a, U x i * (star (U x' i) * ψ (x', y)) =
          (∑ i : a, U x i * star (U x' i)) * ψ (x', y) := fun x' => by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by ring
      simp_rw [hinner]
      have hUU : ∀ x' : a, ∑ i : a, U x i * star (U x' i) = if x = x' then 1 else 0 := fun x' => by
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using
          congr_fun (congr_fun hUUh x) x'
      simp_rw [hUU]
      simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [hexpand]
    have hw_zero : ∀ i : a, ¬ 0 < lam i → w i y = 0 := by
      intro i hi
      have h0 : lam i = 0 := le_antisymm (not_lt.mp hi) (hρ.1.eigenvalues_nonneg i)
      have hnorm := hw_inner i i
      simp only [↓reduceIte, h0, Complex.ofReal_zero] at hnorm
      have h1 : ∀ y' : b, star (w i y') * w i y' = ((‖w i y'‖ ^ 2 : ℝ) : ℂ) := fun y' => by
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      simp_rw [h1, ← Complex.ofReal_sum] at hnorm
      have hsum0 : ∑ y' : b, ‖w i y'‖ ^ 2 = 0 := by exact_mod_cast hnorm
      have hle : ‖w i y‖ ^ 2 ≤ 0 := by
        calc ‖w i y‖ ^ 2 ≤ ∑ y' : b, ‖w i y'‖ ^ 2 :=
              Finset.single_le_sum (f := fun y' => ‖w i y'‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ y)
          _ = 0 := hsum0
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _)))
    have hsplit : ∑ i : a, U x i * w i y = ∑ i ∈ Spos, U x i * w i y := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : 0 < lam i
      · simp [hi]
      · simp [hi, hw_zero i hi]
    rw [hsplit, ← Finset.sum_coe_sort Spos (fun i => U x i * w i y), ← eqv.sum_comp]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [u, v]
    have hsqrt_ne : (Real.sqrt (q k) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr (hq_pos k)))
    have hinv : (Real.sqrt (q k) : ℂ) * (((Real.sqrt (q k))⁻¹ : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, mul_inv_cancel₀ (ne_of_gt (Real.sqrt_pos.mpr (hq_pos k))),
        Complex.ofReal_one]
    calc U x (eqv k).1 * w (eqv k).1 y
      _ = 1 * (U x (eqv k).1 * w (eqv k).1 y) := (one_mul _).symm
      _ = ((Real.sqrt (q k) : ℂ) * (((Real.sqrt (q k))⁻¹ : ℝ) : ℂ)) *
            (U x (eqv k).1 * w (eqv k).1 y) := by rw [hinv]
      _ = (Real.sqrt (q k) : ℂ) * U x (eqv k).1 * ((((Real.sqrt (q k))⁻¹ : ℝ) : ℂ) * w (eqv k).1 y) := by
            ring

private lemma tensorPowVec_schmidtDecomp {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] {r : ℕ} {ψ : a × b → ℂ} {q : Fin r → ℝ}
    {u : Fin r → a → ℂ} {v : Fin r → b → ℂ} (hS : IsSchmidtDecomp ψ q u v) (n : ℕ) :
    IsSchmidtDecomp (tensorPowVec ψ n)
      (fun w : Fin n → Fin r => ∏ t : Fin n, q (w t))
      (fun w x => ∏ t : Fin n, u (w t) (x t))
      (fun w y => ∏ t : Fin n, v (w t) (y t)) := by
  rcases hS with ⟨hq_nn, hu, hv, hψ_eq⟩
  refine ⟨fun w => Finset.prod_nonneg fun t _ => hq_nn (w t), ?_, ?_, ?_⟩
  · intro w₁ w₂
    have hprod : ∀ x : Fin n → a,
        star (∏ t : Fin n, u (w₁ t) (x t)) * (∏ t : Fin n, u (w₂ t) (x t)) =
          ∏ t : Fin n, (star (u (w₁ t) (x t)) * u (w₂ t) (x t)) := by
      intro x; rw [star_prod, ← Finset.prod_mul_distrib]
    simp_rw [hprod]
    rw [← Fintype.prod_sum (fun (t : Fin n) (x : a) => star (u (w₁ t) x) * u (w₂ t) x)]
    simp_rw [hu _ _]
    by_cases hEq : w₁ = w₂
    · subst hEq; simp
    · rw [if_neg hEq]
      have hne : ∃ t : Fin n, w₁ t ≠ w₂ t := by
        by_contra hall; push Not at hall; exact hEq (funext hall)
      rcases hne with ⟨t, ht⟩
      exact Finset.prod_eq_zero (Finset.mem_univ t) (by simp [ht])
  · intro w₁ w₂
    have hprod : ∀ y : Fin n → b,
        star (∏ t : Fin n, v (w₁ t) (y t)) * (∏ t : Fin n, v (w₂ t) (y t)) =
          ∏ t : Fin n, (star (v (w₁ t) (y t)) * v (w₂ t) (y t)) := by
      intro y; rw [star_prod, ← Finset.prod_mul_distrib]
    simp_rw [hprod]
    rw [← Fintype.prod_sum (fun (t : Fin n) (y : b) => star (v (w₁ t) y) * v (w₂ t) y)]
    simp_rw [hv _ _]
    by_cases hEq : w₁ = w₂
    · subst hEq; simp
    · rw [if_neg hEq]
      have hne : ∃ t : Fin n, w₁ t ≠ w₂ t := by
        by_contra hall; push Not at hall; exact hEq (funext hall)
      rcases hne with ⟨t, ht⟩
      exact Finset.prod_eq_zero (Finset.mem_univ t) (by simp [ht])
  · intro x y
    unfold tensorPowVec
    have h1 : ∀ t : Fin n, ψ (x t, y t) = ∑ k : Fin r, (Real.sqrt (q k) : ℂ) * u k (x t) * v k (y t) :=
      fun t => hψ_eq (x t) (y t)
    simp_rw [h1]
    rw [Fintype.prod_sum (fun (t : Fin n) (k : Fin r) => (Real.sqrt (q k) : ℂ) * u k (x t) * v k (y t))]
    refine Finset.sum_congr rfl fun w _ => ?_
    have hsqrt : (Real.sqrt (∏ t : Fin n, q (w t)) : ℂ) = ∏ t : Fin n, (Real.sqrt (q (w t)) : ℂ) := by
      rw [← Complex.ofReal_prod]
      congr 1
      have hsq : (∏ t : Fin n, Real.sqrt (q (w t))) ^ 2 = ∏ t : Fin n, q (w t) := by
        rw [← Finset.prod_pow]
        refine Finset.prod_congr rfl fun t _ => Real.sq_sqrt (hq_nn (w t))
      exact (Real.sqrt_eq_iff_eq_sq (Finset.prod_nonneg fun t _ => hq_nn (w t))
        (Finset.prod_nonneg fun t _ => Real.sqrt_nonneg _)).mpr hsq.symm
    rw [hsqrt, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]

/-! ### Part 4: Verification that `entEntropy` satisfies (P0)–(P4) -/

private lemma entEntropy_satisfies_all (E : BipartiteFunctional)
    (hE : ∀ ⦃a b : Type⦄ [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] (ψ : a × b → ℂ),
      IsUnitVec ψ → E (pureState ψ) = entEntropy ψ) :
    P0 E ∧ P1 E ∧ P2 E ∧ P3 E ∧ P4 E := by
  have hP2 : P2 E := by
    rw [DHRUniq.P2_iff_P2prime_and_majorization]
    refine ⟨?_, ?_⟩
    · intro a b a' b' _ _ _ _ _ _ _ _ ψ φ hψ hφ hsc
      rw [hE ψ hψ, hE φ hφ, (schmidtCoeffs_props ψ hψ).2.2.2,
        (schmidtCoeffs_props φ hφ).2.2.2, hsc]
    · intro a b a' b' _ _ _ _ _ _ _ _ ψ φ hψ hφ hmaj
      rw [hE ψ hψ, hE φ hφ, (schmidtCoeffs_props ψ hψ).2.2.2,
        (schmidtCoeffs_props φ hφ).2.2.2]
      have hp1 := schmidtCoeffs_props ψ hψ
      have hp2 := schmidtCoeffs_props φ hφ
      exact shannon_schur_concave hp1.1 hp2.1 hp1.2.1 hp2.2.1 hp2.2.2.1 hmaj
  have hP4 : P4 E := by
    intro a b _ _ _ _ ψ n hn hψ
    rw [hE (tensorPowVec ψ n) (isUnitVec_tensorPowVec hψ n), hE ψ hψ]
    rcases exists_schmidtDecomp_pos hψ with ⟨r, q, u, v, hq_pos, hq_sum, hS⟩
    have hEntψ : entEntropy ψ = - ∑ k : Fin r, q k * Real.logb 2 (q k) :=
      entEntropy_eq_of_isSchmidtDecomp hψ hS
    have hSn := tensorPowVec_schmidtDecomp hS n
    have hEntn : entEntropy (tensorPowVec ψ n) =
        - ∑ w : Fin n → Fin r, (∏ t : Fin n, q (w t)) * Real.logb 2 (∏ t : Fin n, q (w t)) :=
      entEntropy_eq_of_isSchmidtDecomp (isUnitVec_tensorPowVec hψ n) hSn
    have hlog_prod : ∀ w : Fin n → Fin r,
        Real.logb 2 (∏ t : Fin n, q (w t)) = ∑ s : Fin n, Real.logb 2 (q (w s)) := by
      intro w
      rw [Real.logb, Real.log_prod (fun t _ => ne_of_gt (hq_pos (w t))), Finset.sum_div]
      rfl
    have hcalc : ∑ w : Fin n → Fin r, (∏ t : Fin n, q (w t)) * Real.logb 2 (∏ t : Fin n, q (w t)) =
        (n : ℝ) * ∑ k : Fin r, q k * Real.logb 2 (q k) := by
      simp_rw [hlog_prod, Finset.mul_sum]
      rw [Finset.sum_comm]
      have hcoord : ∀ s : Fin n,
          ∑ w : Fin n → Fin r, (∏ t : Fin n, q (w t)) * Real.logb 2 (q (w s)) =
            ∑ k : Fin r, q k * Real.logb 2 (q k) := by
        intro s
        have hterm : ∀ w : Fin n → Fin r,
            (∏ t : Fin n, q (w t)) * Real.logb 2 (q (w s)) =
              ∏ t : Fin n, (if t = s then q (w t) * Real.logb 2 (q (w t)) else q (w t)) := by
          intro w
          rw [← Finset.mul_prod_erase Finset.univ (fun t => q (w t)) (Finset.mem_univ s)]
          conv_rhs =>
            rw [← Finset.mul_prod_erase Finset.univ
              (fun t => if t = s then q (w t) * Real.logb 2 (q (w t)) else q (w t)) (Finset.mem_univ s)]
          simp only [↓reduceIte]
          have herase : ∏ t ∈ Finset.univ.erase s,
              (if t = s then q (w t) * Real.logb 2 (q (w t)) else q (w t)) =
              ∏ t ∈ Finset.univ.erase s, q (w t) := by
            refine Finset.prod_congr rfl fun t ht => by simp [(Finset.mem_erase.mp ht).1]
          rw [herase]; ring
        simp_rw [hterm]
        rw [← Fintype.prod_sum (fun (t : Fin n) (k : Fin r) =>
          if t = s then q k * Real.logb 2 (q k) else q k)]
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s)]
        simp only [↓reduceIte]
        have hrest : ∏ t ∈ Finset.univ.erase s,
            ∑ k : Fin r, (if t = s then q k * Real.logb 2 (q k) else q k) = 1 := by
          refine Finset.prod_eq_one fun t ht => ?_
          simp only [(Finset.mem_erase.mp ht).1, ↓reduceIte, hq_sum]
        rw [hrest, mul_one]
      simp_rw [hcoord, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.mul_sum]
    rw [hEntn, hcalc, hEntψ]
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hn0]
  have hP1prime : P1prime E := by
    unfold P1prime
    have hrep : IsMaxEntRep 2 (psiPlus 2) := by
      refine ⟨by norm_num, fun i x => if x = i then 1 else 0, fun i y => if y = i then 1 else 0,
        fun _ => by positivity, ?_, ?_, ?_⟩
      · intro i j; by_cases h : i = j
        · subst h; simp
        · simp [h, Ne.symm h]
      · intro i j; by_cases h : i = j
        · subst h; simp
        · simp [h, Ne.symm h]
      · intro x y
        simp only [psiPlus, mul_ite, mul_one, mul_zero, one_div, Real.sqrt_inv]
        by_cases h : x = y
        · subst h; simp
        · simp [h]
    have hunit : IsUnitVec (psiPlus 2) := by
      unfold IsUnitVec psiPlus
      rw [Fintype.sum_prod_type]
      simp [Fin.sum_univ_two, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    rw [hE (psiPlus 2) hunit]
    rcases hrep with ⟨_, e, f, hS⟩
    rw [entEntropy_eq_of_isSchmidtDecomp hunit hS]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_ofNat, one_div, Real.logb_inv, Real.logb_self_eq_one one_lt_two]
    norm_num
  have h01 := (DHRUniq.lemma_11 E hP1prime hP2 hP4).1
  have hP3 : P3 E := by
    intro a b _ _ _ _ ψ φ hψ hφ htn
    have hfn : (fun n => (E (pureState (ψ n)) - E (pureState (φ n))) /
        (1 + Real.logb 2 ((Fintype.card (a n) : ℝ) * (Fintype.card (b n) : ℝ)))) =
        (fun n => (entEntropy (ψ n) - entEntropy (φ n)) /
          (1 + Real.logb 2 ((Fintype.card (a n) : ℝ) * (Fintype.card (b n) : ℝ)))) := by
      ext n; rw [hE (ψ n) (hψ n), hE (φ n) (hφ n)]
    rw [hfn]
    let t : ℕ → ℝ := fun n =>
      traceNorm (partialTraceRight (pureState (ψ n)) - partialTraceRight (pureState (φ n)))
    have ht_nonneg : ∀ n, 0 ≤ t n := fun n => by
      have hH : (partialTraceRight (pureState (ψ n)) - partialTraceRight (pureState (φ n))).IsHermitian :=
        ((partialTraceRight_pureState_isDensityOperator (hψ n)).1.isHermitian.sub
          (partialTraceRight_pureState_isDensityOperator (hφ n)).1.isHermitian)
      unfold t traceNorm
      have hpsd : (CFC.sqrt ((partialTraceRight (pureState (ψ n)) - partialTraceRight (pureState (φ n)))ᴴ *
          (partialTraceRight (pureState (ψ n)) - partialTraceRight (pureState (φ n))))).PosSemidef :=
        Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
      have htr := hpsd.isHermitian.trace_eq_sum_eigenvalues
      rw [htr, Complex.re_sum]
      exact Finset.sum_nonneg fun i _ => by simpa using hpsd.eigenvalues_nonneg i
    have ht_le : ∀ n, t n ≤ traceNorm (pureState (ψ n) - pureState (φ n)) := fun n =>
      DHRUniq.traceNorm_partialTrace_le (pureState (ψ n)) (pureState (φ n))
        (pureState_isDensityOperator (hψ n)) (pureState_isDensityOperator (hφ n))
    have ht_tend : Tendsto t atTop (𝓝 0) :=
      squeeze_zero ht_nonneg ht_le htn
    have hneg_tend : Tendsto (fun n => t n + Real.negMulLog (t n)) atTop (𝓝 0) := by
      have h2 : Tendsto (fun n => Real.negMulLog (t n)) atTop (𝓝 (Real.negMulLog 0)) :=
        (Real.continuous_negMulLog.tendsto 0).comp ht_tend
      rw [Real.negMulLog_zero] at h2
      simpa using ht_tend.add h2
    refine squeeze_zero_norm' ?_ hneg_tend
    have hev : ∀ᶠ n in atTop, t n ≤ 1 / 3 :=
      ht_tend.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 3))
    filter_upwards [hev] with n hclose
    have ha_pos : 1 ≤ Fintype.card (a n) := by
      by_contra h0; push Not at h0
      have hcard0 : Fintype.card (a n) = 0 := by omega
      have : IsEmpty (a n) := Fintype.card_eq_zero_iff.mp hcard0
      have hsum0 : ∑ z : a n × b n, ‖ψ n z‖ ^ 2 = 0 := by
        rw [Fintype.sum_prod_type]; simp
      have := hψ n; unfold IsUnitVec at this; linarith
    have hb_pos : 1 ≤ Fintype.card (b n) := by
      by_contra h0; push Not at h0
      have hcard0 : Fintype.card (b n) = 0 := by omega
      have : IsEmpty (b n) := Fintype.card_eq_zero_iff.mp hcard0
      have hsum0 : ∑ z : a n × b n, ‖ψ n z‖ ^ 2 = 0 := by
        rw [Fintype.sum_prod_type]; simp
      have := hψ n; unfold IsUnitVec at this; linarith
    have hlog_a_nn : 0 ≤ Real.logb 2 (Fintype.card (a n) : ℝ) :=
      Real.logb_nonneg one_lt_two (by exact_mod_cast ha_pos)
    have hlog_ab_ge : Real.logb 2 (Fintype.card (a n) : ℝ) ≤
        Real.logb 2 ((Fintype.card (a n) : ℝ) * (Fintype.card (b n) : ℝ)) := by
      apply Real.logb_le_logb_of_le one_lt_two (by exact_mod_cast ha_pos)
      have hb1 : (1 : ℝ) ≤ Fintype.card (b n) := by exact_mod_cast hb_pos
      have ha0 : (0 : ℝ) ≤ Fintype.card (a n) := Nat.cast_nonneg _
      nlinarith
    have hden_ge_one : 1 ≤ 1 + Real.logb 2 ((Fintype.card (a n) : ℝ) * (Fintype.card (b n) : ℝ)) := by
      linarith
    have hden_pos : 0 < 1 + Real.logb 2 ((Fintype.card (a n) : ℝ) * (Fintype.card (b n) : ℝ)) := by
      linarith
    have hfannes := DHRUniq.fannes_inequality (partialTraceRight (pureState (ψ n)))
      (partialTraceRight (pureState (φ n)))
      (partialTraceRight_pureState_isDensityOperator (hψ n))
      (partialTraceRight_pureState_isDensityOperator (hφ n)) hclose
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hden_pos, div_le_iff₀ hden_pos]
    have h1 : t n * Real.logb 2 (Fintype.card (a n) : ℝ) ≤
        t n * (1 + Real.logb 2 ((Fintype.card (a n) : ℝ) * (Fintype.card (b n) : ℝ))) :=
      mul_le_mul_of_nonneg_left (by linarith) (ht_nonneg n)
    have hneg_nn : 0 ≤ Real.negMulLog (t n) :=
      Real.negMulLog_nonneg (ht_nonneg n) (by linarith)
    have h2 : Real.negMulLog (t n) ≤
        Real.negMulLog (t n) * (1 + Real.logb 2 ((Fintype.card (a n) : ℝ) * (Fintype.card (b n) : ℝ))) :=
      le_mul_of_one_le_right hneg_nn hden_ge_one
    change |vonNeumann (partialTraceRight (pureState (ψ n))) -
      vonNeumann (partialTraceRight (pureState (φ n)))| ≤ _
    linarith
  exact ⟨h01.1, h01.2, hP2, hP3, hP4⟩

/-! ### Part 5: Asymptotic Equipartition Property (AEP) and regularization limit -/

private lemma exists_typical_set {r : ℕ} (q : Fin r → ℝ) (hq_pos : ∀ k, 0 < q k)
    (hq_sum : ∑ k : Fin r, q k = 1) (ε : ℝ) (hε : 0 < ε) :
    let S : ℝ := - ∑ k : Fin r, q k * Real.logb 2 (q k)
    ∃ N : ℕ, 1 ≤ N ∧ ∀ n, N ≤ n →
      let p : (Fin n → Fin r) → ℝ := fun w => ∏ t : Fin n, q (w t)
      let TYP : Finset (Fin n → Fin r) := Finset.univ.filter fun w =>
        (2 : ℝ) ^ (-((n : ℝ) * (S + ε))) ≤ p w ∧ p w ≤ (2 : ℝ) ^ (-((n : ℝ) * (S - ε)))
      (∀ w ∈ TYP, (2 : ℝ) ^ (-((n : ℝ) * (S + ε))) ≤ p w ∧ p w ≤ (2 : ℝ) ^ (-((n : ℝ) * (S - ε)))) ∧
      1 - ε ≤ ∑ w ∈ TYP, p w ∧
      (TYP.card : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * (S + ε)) := by
  intro S
  let X : Fin r → ℝ := fun k => - Real.logb 2 (q k) - S
  have hEX : ∑ k : Fin r, q k * X k = 0 := by
    simp only [X, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hq_sum, one_mul, S]
    simp only [mul_neg, Finset.sum_neg_distrib, sub_self]
  let V : ℝ := ∑ k : Fin r, q k * (X k) ^ 2
  have hV_nn : 0 ≤ V := Finset.sum_nonneg fun k _ => mul_nonneg (le_of_lt (hq_pos k)) (sq_nonneg _)
  refine ⟨max 1 (Nat.ceil (V / ε ^ 3)), le_max_left _ _, ?_⟩
  intro n hn p TYP
  have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hp_pos : ∀ w : Fin n → Fin r, 0 < p w := fun w =>
    Finset.prod_pos fun t _ => hq_pos (w t)
  have hp_sum : ∑ w : Fin n → Fin r, p w = 1 := by
    simp only [p]
    rw [← Fintype.prod_sum (fun (_ : Fin n) (k : Fin r) => q k)]
    simp [hq_sum]
  refine ⟨fun w hw => (Finset.mem_filter.mp hw).2, ?_, ?_⟩
  · -- Chebyshev bound for ∑_{w ∈ TYP} p w ≥ 1 - ε
    have hvar : ∑ w : Fin n → Fin r, p w * (∑ t : Fin n, X (w t)) ^ 2 = (n : ℝ) * V := by
      have hsq : ∀ w : Fin n → Fin r,
          p w * (∑ t : Fin n, X (w t)) ^ 2 =
            ∑ s : Fin n, ∑ t : Fin n, p w * (X (w s) * X (w t)) := by
        intro w
        rw [sq, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
      simp_rw [hsq]
      trans ∑ s : Fin n, ∑ t : Fin n, ∑ w : Fin n → Fin r, p w * (X (w s) * X (w t))
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ => Finset.sum_comm
      · have hpair : ∀ s t : Fin n,
            ∑ w : Fin n → Fin r, p w * (X (w s) * X (w t)) = if s = t then V else 0 := by
          intro s t
          by_cases hst : s = t
          · subst hst
            simp only [↓reduceIte]
            have hfact : ∀ w : Fin n → Fin r,
                p w * (X (w s) * X (w s)) =
                  ∏ j : Fin n, (if j = s then q (w j) * (X (w j)) ^ 2 else q (w j)) := by
              intro w
              simp only [p]
              rw [← Finset.mul_prod_erase Finset.univ (fun j => q (w j)) (Finset.mem_univ s)]
              conv_rhs =>
                rw [← Finset.mul_prod_erase Finset.univ
                  (fun j => if j = s then q (w j) * (X (w j)) ^ 2 else q (w j)) (Finset.mem_univ s)]
              simp only [↓reduceIte]
              have her : ∏ j ∈ Finset.univ.erase s,
                  (if j = s then q (w j) * (X (w j)) ^ 2 else q (w j)) =
                  ∏ j ∈ Finset.univ.erase s, q (w j) :=
                Finset.prod_congr rfl fun j hj => by simp [(Finset.mem_erase.mp hj).1]
              rw [her]; ring
            simp_rw [hfact]
            rw [← Fintype.prod_sum (fun (j : Fin n) (k : Fin r) =>
              if j = s then q k * (X k) ^ 2 else q k)]
            rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s)]
            simp only [↓reduceIte]
            have hrest : ∏ j ∈ Finset.univ.erase s,
                ∑ k : Fin r, (if j = s then q k * (X k) ^ 2 else q k) = 1 :=
              Finset.prod_eq_one fun j hj => by simp [(Finset.mem_erase.mp hj).1, hq_sum]
            rw [hrest, mul_one]
          · simp only [hst, ↓reduceIte]
            have hfact : ∀ w : Fin n → Fin r,
                p w * (X (w s) * X (w t)) =
                  ∏ j : Fin n, (if j = s then q (w j) * X (w j) else
                    if j = t then q (w j) * X (w j) else q (w j)) := by
              intro w
              simp only [p]
              have ht_mem : t ∈ Finset.univ.erase s := Finset.mem_erase.mpr ⟨Ne.symm hst, Finset.mem_univ t⟩
              rw [← Finset.mul_prod_erase Finset.univ (fun j => q (w j)) (Finset.mem_univ s),
                ← Finset.mul_prod_erase (Finset.univ.erase s) (fun j => q (w j)) ht_mem]
              conv_rhs =>
                rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s),
                  ← Finset.mul_prod_erase (Finset.univ.erase s) _ ht_mem]
              simp only [↓reduceIte, Ne.symm hst]
              have her : ∏ j ∈ (Finset.univ.erase s).erase t,
                  (if j = s then q (w j) * X (w j) else if j = t then q (w j) * X (w j) else q (w j)) =
                  ∏ j ∈ (Finset.univ.erase s).erase t, q (w j) := by
                refine Finset.prod_congr rfl fun j hj => ?_
                have hjt := (Finset.mem_erase.mp hj).1
                have hjs := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
                simp [hjs, hjt]
              rw [her]; ring
            simp_rw [hfact]
            rw [← Fintype.prod_sum (fun (j : Fin n) (k : Fin r) =>
              if j = s then q k * X k else if j = t then q k * X k else q k)]
            exact Finset.prod_eq_zero (Finset.mem_univ s) (by simp [hEX])
        simp_rw [hpair]
        simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    -- Show w ∉ TYP → (n * ε) ^ 2 ≤ (∑ t, X (w t)) ^ 2
    have hnotTYP : ∀ w ∈ TYPᶜ, ((n : ℝ) * ε) ^ 2 ≤ (∑ t : Fin n, X (w t)) ^ 2 := by
      intro w hw
      have hnot : ¬ ((2 : ℝ) ^ (-((n : ℝ) * (S + ε))) ≤ p w ∧ p w ≤ (2 : ℝ) ^ (-((n : ℝ) * (S - ε)))) := by
        simpa [TYP] using hw
      have hlogp : ∑ t : Fin n, X (w t) = - Real.logb 2 (p w) - (n : ℝ) * S := by
        simp only [X, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, Finset.sum_neg_distrib, p, Real.logb,
          Real.log_prod (fun t _ => ne_of_gt (hq_pos (w t))), Finset.sum_div]
      have habs : (n : ℝ) * ε < |∑ t : Fin n, X (w t)| := by
        by_contra hle
        push Not at hle
        rw [abs_le, hlogp] at hle
        apply hnot
        have h1 : -((n : ℝ) * (S + ε)) ≤ Real.logb 2 (p w) := by linarith
        have h2 : Real.logb 2 (p w) ≤ -((n : ℝ) * (S - ε)) := by linarith
        constructor
        · calc (2 : ℝ) ^ (-((n : ℝ) * (S + ε))) ≤ (2 : ℝ) ^ Real.logb 2 (p w) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) h1
            _ = p w := Real.rpow_logb two_pos (by norm_num) (hp_pos w)
        · calc p w = (2 : ℝ) ^ Real.logb 2 (p w) := (Real.rpow_logb two_pos (by norm_num) (hp_pos w)).symm
            _ ≤ (2 : ℝ) ^ (-((n : ℝ) * (S - ε))) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) h2
      have hsq_lt : ((n : ℝ) * ε) ^ 2 ≤ |∑ t : Fin n, X (w t)| ^ 2 := by
        nlinarith [mul_pos hn_pos hε, abs_nonneg (∑ t : Fin n, X (w t))]
      rwa [sq_abs] at hsq_lt
    have hmarkov : ((n : ℝ) * ε) ^ 2 * ∑ w ∈ TYPᶜ, p w ≤ (n : ℝ) * V := by
      calc ((n : ℝ) * ε) ^ 2 * ∑ w ∈ TYPᶜ, p w
        _ = ∑ w ∈ TYPᶜ, p w * ((n : ℝ) * ε) ^ 2 := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun w _ => mul_comm _ _
        _ ≤ ∑ w ∈ TYPᶜ, p w * (∑ t : Fin n, X (w t)) ^ 2 :=
              Finset.sum_le_sum fun w hw => mul_le_mul_of_nonneg_left (hnotTYP w hw) (le_of_lt (hp_pos w))
        _ ≤ ∑ w : Fin n → Fin r, p w * (∑ t : Fin n, X (w t)) ^ 2 :=
              Finset.sum_le_univ_sum_of_nonneg fun w => mul_nonneg (le_of_lt (hp_pos w)) (sq_nonneg _)
        _ = (n : ℝ) * V := hvar
    have hcomp_le : ∑ w ∈ TYPᶜ, p w ≤ ε := by
      have hn_ceil : V / ε ^ 3 ≤ (n : ℝ) :=
        le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (le_max_right _ _) hn)
      have hε3_pos : 0 < ε ^ 3 := pow_pos hε 3
      have hV_le : V ≤ (n : ℝ) * ε ^ 3 := (div_le_iff₀ hε3_pos).mp hn_ceil
      have hnε2_pos : 0 < ((n : ℝ) * ε) ^ 2 := sq_pos_of_pos (mul_pos hn_pos hε)
      have hle : ((n : ℝ) * ε) ^ 2 * ∑ w ∈ TYPᶜ, p w ≤ ((n : ℝ) * ε) ^ 2 * ε := by
        calc ((n : ℝ) * ε) ^ 2 * ∑ w ∈ TYPᶜ, p w ≤ (n : ℝ) * V := hmarkov
          _ ≤ (n : ℝ) * ((n : ℝ) * ε ^ 3) := mul_le_mul_of_nonneg_left hV_le (le_of_lt hn_pos)
          _ = ((n : ℝ) * ε) ^ 2 * ε := by ring
      exact le_of_mul_le_mul_left hle hnε2_pos
    have hsum_split : ∑ w ∈ TYP, p w + ∑ w ∈ TYPᶜ, p w = 1 := by
      rw [Finset.sum_add_sum_compl, hp_sum]
    linarith
  · -- Cardinality bound: TYP.card ≤ 2 ^ (n * (S + ε))
    have hlow : (TYP.card : ℝ) * (2 : ℝ) ^ (-((n : ℝ) * (S + ε))) ≤ 1 := by
      calc (TYP.card : ℝ) * (2 : ℝ) ^ (-((n : ℝ) * (S + ε)))
        _ = ∑ _w ∈ TYP, (2 : ℝ) ^ (-((n : ℝ) * (S + ε))) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ w ∈ TYP, p w := Finset.sum_le_sum fun w hw => (Finset.mem_filter.mp hw).2.1
        _ ≤ ∑ w : Fin n → Fin r, p w := Finset.sum_le_univ_sum_of_nonneg fun w => le_of_lt (hp_pos w)
        _ = 1 := hp_sum
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ ((n : ℝ) * (S + ε)) := Real.rpow_pos_of_pos two_pos _
    have hmul := mul_le_mul_of_nonneg_right hlow (le_of_lt hpow_pos)
    rw [mul_assoc, ← Real.rpow_add two_pos, neg_add_cancel, Real.rpow_zero, mul_one, one_mul] at hmul
    exact hmul

private lemma truncatedState_overlap_and_unit {ι a b : Type} [Fintype ι] [DecidableEq ι]
    [Fintype a] [Fintype b] {ψ : a × b → ℂ} {p : ι → ℝ} {e : ι → a → ℂ} {f : ι → b → ℂ}
    {TYP : Finset ι} (hS : IsSchmidtDecomp ψ p e f) (hp_pos : 0 < ∑ i ∈ TYP, p i) :
    IsUnitVec (truncatedState TYP p e f) ∧
    ‖∑ z : a × b, star (ψ z) * truncatedState TYP p e f z‖ ^ 2 = ∑ i ∈ TYP, p i := by
  rcases hS with ⟨hp_nn, he, hf, hψ_eq⟩
  set p_tot := ∑ i ∈ TYP, p i
  have hinner_gen : ∀ (c₁ c₂ : ι → ℂ),
      ∑ z : a × b, star (∑ i : ι, c₁ i * e i z.1 * f i z.2) *
          (∑ j : ι, c₂ j * e j z.1 * f j z.2) =
        ∑ i : ι, star (c₁ i) * c₂ i := by
    intro c₁ c₂
    rw [Fintype.sum_prod_type]
    have h1 : ∀ x y, star (∑ i : ι, c₁ i * e i x * f i y) * (∑ j : ι, c₂ j * e j x * f j y) =
        ∑ i : ι, ∑ j : ι, (star (c₁ i) * c₂ j) * (star (e i x) * e j x) * (star (f i y) * f j y) := by
      intro x y
      rw [star_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by simp only [star_mul']; ring
    simp_rw [h1]
    trans ∑ i : ι, ∑ j : ι, (star (c₁ i) * c₂ j) *
        (∑ x : a, star (e i x) * e j x) * (∑ y : b, star (f i y) * f j y)
    · trans ∑ x : a, ∑ i : ι, ∑ j : ι, ∑ y : b,
          (star (c₁ i) * c₂ j) * (star (e i x) * e j x) * (star (f i y) * f j y)
      · refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
      · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => ?_
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum]
    · simp_rw [he _ _, hf _ _]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hterm : ∀ j : ι, (star (c₁ i) * c₂ j) * (if i = j then (1 : ℂ) else 0) *
          (if i = j then (1 : ℂ) else 0) = if j = i then star (c₁ i) * c₂ i else 0 := by
        intro j; by_cases hij : j = i
        · subst hij; simp
        · simp [hij, Ne.symm hij]
      simp_rw [hterm]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  let cψ : ι → ℂ := fun i => (Real.sqrt (p i) : ℂ)
  let cφ : ι → ℂ := fun i => if i ∈ TYP then (((Real.sqrt p_tot)⁻¹ : ℝ) : ℂ) * (Real.sqrt (p i) : ℂ) else 0
  have hψ_form : ∀ z : a × b, ψ z = ∑ i : ι, cψ i * e i z.1 * f i z.2 := fun ⟨x, y⟩ => hψ_eq x y
  have hφ_form : ∀ z : a × b, truncatedState TYP p e f z = ∑ i : ι, cφ i * e i z.1 * f i z.2 := by
    intro ⟨x, y⟩
    simp only [truncatedState, cφ, Finset.mul_sum]
    symm
    rw [← Finset.sum_subset (Finset.subset_univ TYP)]
    · refine Finset.sum_congr rfl fun i hi => by simp only [hi, ↓reduceIte, p_tot]; ring
    · intro i _ hi; simp [hi]
  constructor
  · have hsum : ∑ z : a × b, star (truncatedState TYP p e f z) * truncatedState TYP p e f z = 1 := by
      simp_rw [hφ_form]
      rw [hinner_gen cφ cφ]
      have hterm : ∀ i : ι, star (cφ i) * cφ i = if i ∈ TYP then ((p i / p_tot : ℝ) : ℂ) else 0 := by
        intro i; simp only [cφ]
        by_cases hi : i ∈ TYP
        · simp only [hi, ↓reduceIte, star_mul', Complex.star_def, Complex.conj_ofReal]
          rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
          congr 1
          have h1 : (Real.sqrt p_tot)⁻¹ * (Real.sqrt p_tot)⁻¹ = p_tot⁻¹ := by
            rw [← mul_inv, Real.mul_self_sqrt (le_of_lt hp_pos)]
          have h2 : Real.sqrt (p i) * Real.sqrt (p i) = p i := Real.mul_self_sqrt (hp_nn i)
          calc (Real.sqrt p_tot)⁻¹ * Real.sqrt (p i) * ((Real.sqrt p_tot)⁻¹ * Real.sqrt (p i))
            _ = ((Real.sqrt p_tot)⁻¹ * (Real.sqrt p_tot)⁻¹) * (Real.sqrt (p i) * Real.sqrt (p i)) := by ring
            _ = p_tot⁻¹ * p i := by rw [h1, h2]
            _ = p i / p_tot := by rw [div_eq_inv_mul]
        · simp [hi]
      simp_rw [hterm, ← Finset.sum_filter]
      have hfilt : Finset.univ.filter (fun i : ι => i ∈ TYP) = TYP := by ext i; simp
      rw [hfilt, ← Complex.ofReal_sum, ← Finset.sum_div, div_self (ne_of_gt hp_pos), Complex.ofReal_one]
    unfold IsUnitVec
    have h1 : ∀ z : a × b, star (truncatedState TYP p e f z) * truncatedState TYP p e f z =
        ((‖truncatedState TYP p e f z‖ ^ 2 : ℝ) : ℂ) := fun z => by
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp_rw [h1, ← Complex.ofReal_sum] at hsum
    exact_mod_cast hsum
  · simp_rw [hψ_form, hφ_form]
    rw [hinner_gen cψ cφ]
    have hterm : ∀ i : ι, star (cψ i) * cφ i = if i ∈ TYP then (((Real.sqrt p_tot)⁻¹ * p i : ℝ) : ℂ) else 0 := by
      intro i; simp only [cψ, cφ]
      by_cases hi : i ∈ TYP
      · simp only [hi, ↓reduceIte, Complex.star_def, Complex.conj_ofReal]
        rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
        congr 1
        calc Real.sqrt (p i) * ((Real.sqrt p_tot)⁻¹ * Real.sqrt (p i))
          _ = (Real.sqrt p_tot)⁻¹ * (Real.sqrt (p i) * Real.sqrt (p i)) := by ring
          _ = (Real.sqrt p_tot)⁻¹ * p i := by rw [Real.mul_self_sqrt (hp_nn i)]
      · simp [hi]
    simp_rw [hterm, ← Finset.sum_filter]
    have hfilt : Finset.univ.filter (fun i : ι => i ∈ TYP) = TYP := by ext i; simp
    rw [hfilt, ← Complex.ofReal_sum, ← Finset.mul_sum, Complex.norm_real, Real.norm_eq_abs,
      sq_abs, mul_pow, inv_pow, Real.sq_sqrt (le_of_lt hp_pos)]
    field_simp [ne_of_gt hp_pos]
    rfl

private lemma tendsto_entEntropy_of_axioms (E : BipartiteFunctional)
    (h0 : P0 E) (h1 : P1 E) (h2 : P2 E) (h3 : P3 E)
    {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (ψ : a × b → ℂ) (hψ : IsUnitVec ψ) :
    Tendsto (fun n : ℕ => E (pureState (tensorPowVec ψ n)) / (n : ℝ)) atTop (𝓝 (entEntropy ψ)) := by
  set S := entEntropy ψ
  rcases exists_schmidtDecomp_pos hψ with ⟨r, q, u, v, hq_pos, hq_sum, hS⟩
  have hS_eq : S = - ∑ k : Fin r, q k * Real.logb 2 (q k) :=
    entEntropy_eq_of_isSchmidtDecomp hψ hS
  have hq_le_one : ∀ k : Fin r, q k ≤ 1 := fun k => by
    calc q k ≤ ∑ j : Fin r, q j :=
          Finset.single_le_sum (f := q) (fun j _ => le_of_lt (hq_pos j)) (Finset.mem_univ k)
      _ = 1 := hq_sum
  have hS_nn : 0 ≤ S := by
    rw [hS_eq, ← Finset.sum_neg_distrib]
    refine Finset.sum_nonneg fun k _ => ?_
    have hlog : Real.logb 2 (q k) ≤ 0 := Real.logb_nonpos one_lt_two (le_of_lt (hq_pos k)) (hq_le_one k)
    nlinarith [hq_pos k]
  by_cases hS0 : S = 0
  · -- Case S = 0: ψ is separable (product state), so E(ψ^{⊗n}) = 0 for all n
    rw [hS0]
    have hq_eq_one : ∀ k : Fin r, q k = 1 := by
      intro k
      by_contra hne
      have hlt : q k < 1 := lt_of_le_of_ne (hq_le_one k) hne
      have hterm_pos : 0 < -(q k * Real.logb 2 (q k)) := by
        have hlog : Real.logb 2 (q k) < 0 := Real.logb_neg one_lt_two (hq_pos k) hlt
        nlinarith [hq_pos k]
      have hle : -(q k * Real.logb 2 (q k)) ≤ S := by
        rw [hS_eq, ← Finset.sum_neg_distrib]
        exact Finset.single_le_sum (f := fun j => -(q j * Real.logb 2 (q j)))
          (fun j _ => by
            have := Real.logb_nonpos one_lt_two (le_of_lt (hq_pos j)) (hq_le_one j)
            nlinarith [hq_pos j]) (Finset.mem_univ k)
      linarith
    have hr1 : r = 1 := by
      have : (r : ℝ) = 1 := by
        calc (r : ℝ) = ∑ _k : Fin r, (1 : ℝ) := by simp
          _ = ∑ k : Fin r, q k := Finset.sum_congr rfl fun k _ => (hq_eq_one k).symm
          _ = 1 := hq_sum
      exact_mod_cast this
    have hr_pos : 0 < r := by omega
    let k0 : Fin r := ⟨0, hr_pos⟩
    have hψ_prod : ∀ x y, ψ (x, y) = u k0 x * v k0 y := by
      intro x y
      rw [hS.2.2.2 x y]
      have huniv : (Finset.univ : Finset (Fin r)) = {k0} := by
        ext k; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        exact Fin.ext (by omega)
      rw [huniv, Finset.sum_singleton, hq_eq_one k0, Real.sqrt_one, Complex.ofReal_one, one_mul]
    have hpow_sep : ∀ n : ℕ, IsSeparable (pureState (tensorPowVec ψ n)) := by
      intro n
      let un : (Fin n → a) → ℂ := fun x => ∏ t : Fin n, u k0 (x t)
      let vn : (Fin n → b) → ℂ := fun y => ∏ t : Fin n, v k0 (y t)
      have hun : IsUnitVec un := by
        have h1 := (tensorPowVec_schmidtDecomp hS n).2.1 (fun _ => k0) (fun _ => k0)
        simp only [↓reduceIte] at h1
        change ∑ x : Fin n → a, star (un x) * un x = 1 at h1
        unfold IsUnitVec
        have h2 : ∀ x : Fin n → a, star (un x) * un x = ((‖un x‖ ^ 2 : ℝ) : ℂ) := fun x => by
          rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        simp_rw [h2, ← Complex.ofReal_sum] at h1
        exact_mod_cast h1
      have hvn : IsUnitVec vn := by
        have h1 := (tensorPowVec_schmidtDecomp hS n).2.2.1 (fun _ => k0) (fun _ => k0)
        simp only [↓reduceIte] at h1
        change ∑ y : Fin n → b, star (vn y) * vn y = 1 at h1
        unfold IsUnitVec
        have h2 : ∀ y : Fin n → b, star (vn y) * vn y = ((‖vn y‖ ^ 2 : ℝ) : ℂ) := fun y => by
          rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        simp_rw [h2, ← Complex.ofReal_sum] at h1
        exact_mod_cast h1
      have hpeq : tensorPowVec ψ n = fun z => un z.1 * vn z.2 := by
        ext ⟨x, y⟩
        simp only [tensorPowVec, hψ_prod, Finset.prod_mul_distrib, un, vn]
      rw [hpeq]
      refine ⟨pureState_isDensityOperator (isUnitVec_prod hun hvn),
        Unit, inferInstance, fun _ => 1, fun _ => pureState un, fun _ => pureState vn,
        fun _ => zero_lt_one, fun _ => pureState_isDensityOperator hun,
        fun _ => pureState_isDensityOperator hvn, ?_⟩
      have hkron : pureState (fun z : (Fin n → a) × (Fin n → b) => un z.1 * vn z.2) =
          pureState un ⊗ₖ pureState vn := by
        ext ⟨x₁, y₁⟩ ⟨x₂, y₂⟩
        simp only [pureState, Matrix.vecMulVec_apply, Matrix.kroneckerMap_apply, Pi.star_apply,
          star_mul']; ring
      rw [hkron]
      simp [hasSum_unique]
    have hE0 : ∀ n : ℕ, E (pureState (tensorPowVec ψ n)) / (n : ℝ) = 0 := fun n => by
      rw [h0 _ (isUnitVec_tensorPowVec hψ n) (hpow_sep n), zero_div]
    simp_rw [hE0]
    exact tendsto_const_nhds
  · -- Case S > 0: diagonal AEP + concentration_dilution + traceNorm_pureState_sub + (P3)
    classical
    have hS_pos : 0 < S := lt_of_le_of_ne hS_nn (Ne.symm hS0)
    let ε0 : ℝ := min (S / 4) (1 / 4)
    have hε0_pos : 0 < ε0 := lt_min (by linarith) (by norm_num)
    let εseq : ℕ → ℝ := fun m => ε0 / ((m : ℝ) + 1)
    have hεseq_pos : ∀ m, 0 < εseq m := fun m => div_pos hε0_pos (by positivity)
    have hεseq_lt : ∀ m, εseq m < min (S / 2) (1 / 2) := fun m => by
      have hm1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
      have hle : εseq m ≤ ε0 := div_le_self (le_of_lt hε0_pos) hm1
      have hlt : ε0 < min (S / 2) (1 / 2) := lt_min
        (lt_of_le_of_lt (min_le_left _ _) (by linarith))
        (lt_of_le_of_lt (min_le_right _ _) (by norm_num))
      exact lt_of_le_of_lt hle hlt
    have hεseq_tend : Tendsto εseq atTop (𝓝 0) := by
      have h1 : Tendsto (fun m : ℕ => ((m : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa [εseq, div_eq_mul_inv] using tendsto_const_nhds.mul h1
    -- For each m, get threshold N1 m (AEP) and N2 m (concentration_dilution)
    have hN1_ex : ∀ m : ℕ, ∃ N : ℕ, 1 ≤ N ∧ ∀ n, N ≤ n →
        let p : (Fin n → Fin r) → ℝ := fun w => ∏ t : Fin n, q (w t)
        let TYP : Finset (Fin n → Fin r) := Finset.univ.filter fun w =>
          (2 : ℝ) ^ (-((n : ℝ) * (S + εseq m))) ≤ p w ∧ p w ≤ (2 : ℝ) ^ (-((n : ℝ) * (S - εseq m)))
        (∀ w ∈ TYP, (2 : ℝ) ^ (-((n : ℝ) * (S + εseq m))) ≤ p w ∧ p w ≤ (2 : ℝ) ^ (-((n : ℝ) * (S - εseq m)))) ∧
        1 - εseq m ≤ ∑ w ∈ TYP, p w ∧
        (TYP.card : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * (S + εseq m)) := fun m => by
      simpa [← hS_eq] using exists_typical_set q hq_pos hq_sum (εseq m) (hεseq_pos m)
    choose N1 hN1_ge1 hN1 using hN1_ex
    have hN2_ex : ∀ m : ℕ, ∃ N : ℕ, ∀ n, N ≤ n → ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (p : ι → ℝ)
        (e : ι → (Fin n → a) → ℂ) (f : ι → (Fin n → b) → ℂ) (TYP : Finset ι),
        IsSchmidtDecomp (tensorPowVec ψ n) p e f →
        (∀ i ∈ TYP, (2 : ℝ) ^ (-((n : ℝ) * (S + εseq m))) ≤ p i ∧
          p i ≤ (2 : ℝ) ^ (-((n : ℝ) * (S - εseq m)))) →
        1 - εseq m ≤ ∑ i ∈ TYP, p i →
        (TYP.card : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * (S + εseq m)) →
        ∃ (da db : ℕ) (Pa Pb : (Fin n → a) × (Fin n → b) → ℂ)
          (Λ Λ' : Matrix ((Fin n → a) × (Fin n → b)) ((Fin n → a) × (Fin n → b)) ℂ →
            Matrix ((Fin n → a) × (Fin n → b)) ((Fin n → a) × (Fin n → b)) ℂ),
          IsMaxEntRep da Pa ∧ IsMaxEntRep db Pb ∧ IsLQCC Λ ∧ IsLQCC Λ' ∧
          Λ (pureState (truncatedState TYP p e f)) = pureState Pa ∧
          |Real.logb 2 da / n - S| < εseq m + 2 / n ∧
          Λ' (pureState Pb) = pureState (truncatedState TYP p e f) ∧
          |Real.logb 2 db / n - S| < εseq m + 1 / n := fun m =>
      DHRUniq.concentration_dilution ψ hψ (εseq m) (hεseq_pos m) (hεseq_lt m)
    choose N2 hN2 using hN2_ex
    -- Build strictly increasing threshold sequence M : ℕ → ℕ
    let M : ℕ → ℕ := Nat.rec (max (N1 0) (N2 0)) (fun m prev => max (prev + 1) (max (N1 (m + 1)) (N2 (m + 1))))
    have hM_strict : StrictMono M := strictMono_nat_of_lt_succ fun m =>
      lt_of_lt_of_le (Nat.lt_succ_self (M m)) (le_max_left _ _)
    have hM_ge_N1 : ∀ m, N1 m ≤ M m := by
      intro m; cases m with
      | zero => exact le_max_left _ _
      | succ m => exact le_trans (le_max_left _ _) (le_max_right _ _)
    have hM_ge_N2 : ∀ m, N2 m ≤ M m := by
      intro m; cases m with
      | zero => exact le_max_right _ _
      | succ m => exact le_trans (le_max_right _ _) (le_max_right _ _)
    have hM_ge_id : ∀ m, m ≤ M m := hM_strict.id_le
    -- Diagonal index mOf n = largest m ≤ n with M m ≤ n (for n ≥ M 0), else 0
    let aux : ℕ → ℕ → ℕ := fun n k =>
      Nat.rec 0 (fun m prev => if M (m + 1) ≤ n then m + 1 else prev) k
    let mOf : ℕ → ℕ := fun n => aux n n
    have haux_le : ∀ n k, M 0 ≤ n → M (aux n k) ≤ n := by
      intro n k hn
      induction k with
      | zero => exact hn
      | succ k ih =>
        change M (if M (k + 1) ≤ n then k + 1 else aux n k) ≤ n
        by_cases h : M (k + 1) ≤ n
        · rw [if_pos h]; exact h
        · rw [if_neg h]; exact ih
    have hmOf_le : ∀ n, M 0 ≤ n → M (mOf n) ≤ n := fun n hn => haux_le n n hn
    have haux_ge : ∀ n k m, m ≤ k → M m ≤ n → m ≤ aux n k := by
      intro n k
      induction k with
      | zero => intro m hm _; omega
      | succ k ih =>
        intro m hm hMm
        change m ≤ if M (k + 1) ≤ n then k + 1 else aux n k
        by_cases h : M (k + 1) ≤ n
        · rw [if_pos h]; exact hm
        · rw [if_neg h]
          have hne : m ≠ k + 1 := fun heq => h (heq ▸ hMm)
          exact ih m (by omega) hMm
    have hmOf_tend : Tendsto mOf atTop atTop := by
      rw [tendsto_atTop_atTop]
      intro m
      refine ⟨M m, fun n hn => ?_⟩
      exact haux_ge n n m (le_trans (hM_ge_id m) hn) hn
    -- Define the sequence of approximating pure states φ n on (Fin n → a) × (Fin n → b)
    let pn : ∀ n : ℕ, (Fin n → Fin r) → ℝ := fun n w => ∏ t : Fin n, q (w t)
    let en : ∀ n : ℕ, (Fin n → Fin r) → (Fin n → a) → ℂ := fun n w x => ∏ t : Fin n, u (w t) (x t)
    let fn : ∀ n : ℕ, (Fin n → Fin r) → (Fin n → b) → ℂ := fun n w y => ∏ t : Fin n, v (w t) (y t)
    let TYPn : ∀ n : ℕ, Finset (Fin n → Fin r) := fun n =>
      Finset.univ.filter fun w =>
        (2 : ℝ) ^ (-((n : ℝ) * (S + εseq (mOf n)))) ≤ pn n w ∧
          pn n w ≤ (2 : ℝ) ^ (-((n : ℝ) * (S - εseq (mOf n))))
    let φn : ∀ n : ℕ, (Fin n → a) × (Fin n → b) → ℂ := fun n =>
      @ite ((Fin n → a) × (Fin n → b) → ℂ) (M 0 ≤ n) (Nat.decLe (M 0) n)
        (truncatedState (TYPn n) (pn n) (en n) (fn n)) (tensorPowVec ψ n)
    have hφn_unit : ∀ n, IsUnitVec (φn n) := by
      intro n
      simp only [φn]
      rcases le_or_gt (M 0) n with hn | hn
      · rw [if_pos hn]
        have h1 := hN1 (mOf n) n (le_trans (hM_ge_N1 (mOf n)) (hmOf_le n hn))
        have hε_half : εseq (mOf n) < 1 / 2 := (lt_min_iff.mp (hεseq_lt (mOf n))).2
        have hp_pos : 0 < ∑ w ∈ TYPn n, pn n w := by linarith [h1.2.1]
        exact (truncatedState_overlap_and_unit (tensorPowVec_schmidtDecomp hS n) hp_pos).1
      · rw [if_neg (not_le.mpr hn)]
        exact isUnitVec_tensorPowVec hψ n
    -- Trace norm ‖P_{ψ^{⊗n}} - P_{φn}‖_1 → 0 via M8 (traceNorm_pureState_sub)
    have htn_tend : Tendsto (fun n => traceNorm (pureState (tensorPowVec ψ n) - pureState (φn n)))
        atTop (𝓝 0) := by
      have hbound_tend : Tendsto (fun n => 2 * Real.sqrt (εseq (mOf n))) atTop (𝓝 0) := by
        have hcomp : Tendsto (fun n => εseq (mOf n)) atTop (𝓝 0) := hεseq_tend.comp hmOf_tend
        have hsq : Tendsto (fun n => Real.sqrt (εseq (mOf n))) atTop (𝓝 (Real.sqrt 0)) :=
          (Real.continuous_sqrt.tendsto 0).comp hcomp
        rw [Real.sqrt_zero] at hsq
        simpa using hsq.const_mul 2
      refine squeeze_zero_norm' ?_ hbound_tend
      filter_upwards [Filter.eventually_ge_atTop (M 0)] with n hn
      have h1 := hN1 (mOf n) n (le_trans (hM_ge_N1 (mOf n)) (hmOf_le n hn))
      have hε_half : εseq (mOf n) < 1 / 2 := (lt_min_iff.mp (hεseq_lt (mOf n))).2
      have hp_pos : 0 < ∑ w ∈ TYPn n, pn n w := by linarith [h1.2.1]
      have hov := truncatedState_overlap_and_unit (tensorPowVec_schmidtDecomp hS n) hp_pos
      have hφeq : φn n = truncatedState (TYPn n) (pn n) (en n) (fn n) := if_pos hn
      rw [hφeq]
      have hM8 := DHRUniq.traceNorm_pureState_sub (tensorPowVec ψ n)
        (truncatedState (TYPn n) (pn n) (en n) (fn n))
        (isUnitVec_tensorPowVec hψ n) hov.1 (εseq (mOf n)) (by rw [hov.2]; exact h1.2.1)
      rw [Real.norm_eq_abs, hM8.1, abs_of_nonneg (mul_nonneg two_pos.le (Real.sqrt_nonneg _))]
      exact hM8.2
    -- Apply (P3) to get (E(ψ^{⊗n}) - E(φn)) / n → 0
    have hP3_app := h3 (fun n => Fin n → a) (fun n => Fin n → b)
      (fun n => tensorPowVec ψ n) φn (fun n => isUnitVec_tensorPowVec hψ n) hφn_unit htn_tend
    have hdiff_tend : Tendsto (fun n : ℕ => (E (pureState (tensorPowVec ψ n)) - E (pureState (φn n))) / (n : ℝ))
        atTop (𝓝 0) := by
      let c_ab : ℝ := Real.logb 2 ((Fintype.card a : ℝ) * (Fintype.card b : ℝ))
      have ha_pos : 1 ≤ Fintype.card a := by
        by_contra h0; push Not at h0
        have : IsEmpty a := Fintype.card_eq_zero_iff.mp (by omega)
        have hsum0 : ∑ z : a × b, ‖ψ z‖ ^ 2 = 0 := by rw [Fintype.sum_prod_type]; simp
        unfold IsUnitVec at hψ; linarith
      have hb_pos : 1 ≤ Fintype.card b := by
        by_contra h0; push Not at h0
        have : IsEmpty b := Fintype.card_eq_zero_iff.mp (by omega)
        have hsum0 : ∑ z : a × b, ‖ψ z‖ ^ 2 = 0 := by rw [Fintype.sum_prod_type]; simp
        unfold IsUnitVec at hψ; linarith
      have hratio_tend : Tendsto (fun n : ℕ =>
          (1 + Real.logb 2 ((Fintype.card (Fin n → a) : ℝ) * (Fintype.card (Fin n → b) : ℝ))) / (n : ℝ))
          atTop (𝓝 c_ab) := by
        have hsimp : ∀ n : ℕ, 1 ≤ n →
            (1 + Real.logb 2 ((Fintype.card (Fin n → a) : ℝ) * (Fintype.card (Fin n → b) : ℝ))) / (n : ℝ) =
              1 / (n : ℝ) + c_ab := by
          intro n hn1
          have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have hcard_eq : (Fintype.card (Fin n → a) : ℝ) * (Fintype.card (Fin n → b) : ℝ) =
              ((Fintype.card a : ℝ) * (Fintype.card b : ℝ)) ^ n := by
            simp [mul_pow]
          rw [hcard_eq, Real.logb_pow]
          dsimp only [c_ab]
          field_simp [hn0]
        have hinv : Tendsto (fun n : ℕ => 1 / (n : ℝ) + c_ab) atTop (𝓝 (0 + c_ab)) :=
          (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).add tendsto_const_nhds
        rw [zero_add] at hinv
        refine hinv.congr' ?_
        filter_upwards [Filter.eventually_ge_atTop 1] with n hn1
        exact (hsimp n hn1).symm
      have hmul := hP3_app.mul hratio_tend
      rw [zero_mul] at hmul
      refine hmul.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with n hn1
      have hcard_eq : (Fintype.card (Fin n → a) : ℝ) * (Fintype.card (Fin n → b) : ℝ) =
          ((Fintype.card a : ℝ) * (Fintype.card b : ℝ)) ^ n := by
        simp [mul_pow]
      have hden_pos : 0 < 1 + Real.logb 2 ((Fintype.card (Fin n → a) : ℝ) * (Fintype.card (Fin n → b) : ℝ)) := by
        rw [hcard_eq, Real.logb_pow]
        have hab1 : (1 : ℝ) ≤ (Fintype.card a : ℝ) * (Fintype.card b : ℝ) := by
          have ha1 : (1 : ℝ) ≤ Fintype.card a := by exact_mod_cast ha_pos
          have hb1 : (1 : ℝ) ≤ Fintype.card b := by exact_mod_cast hb_pos
          nlinarith
        have hlog_nn : 0 ≤ Real.logb 2 ((Fintype.card a : ℝ) * (Fintype.card b : ℝ)) :=
          Real.logb_nonneg one_lt_two hab1
        nlinarith [Nat.cast_nonneg (α := ℝ) n]
      field_simp [ne_of_gt hden_pos]
    -- Sandwich E(φn) / n → S via M9 (concentration_dilution) + (P2) + (P1)
    have hφ_tend : Tendsto (fun n : ℕ => E (pureState (φn n)) / (n : ℝ)) atTop (𝓝 S) := by
      have herr_tend : Tendsto (fun n : ℕ => εseq (mOf n) + 2 / (n : ℝ)) atTop (𝓝 0) := by
        have h1 : Tendsto (fun n => εseq (mOf n)) atTop (𝓝 0) := hεseq_tend.comp hmOf_tend
        have h2 : Tendsto (fun n : ℕ => 2 / (n : ℝ)) atTop (𝓝 0) := by
          simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (2 : ℝ)
        simpa using h1.add h2
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero_norm' ?_ herr_tend
      filter_upwards [Filter.eventually_ge_atTop (max 1 (M 0))] with n hn
      have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn
      have hnM0 : M 0 ≤ n := le_trans (le_max_right _ _) hn
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      have hAEP := hN1 (mOf n) n (le_trans (hM_ge_N1 (mOf n)) (hmOf_le n hnM0))
      rcases hN2 (mOf n) n (le_trans (hM_ge_N2 (mOf n)) (hmOf_le n hnM0))
          (Fin n → Fin r) (pn n) (en n) (fn n) (TYPn n)
          (tensorPowVec_schmidtDecomp hS n) hAEP.1 hAEP.2.1 hAEP.2.2 with
        ⟨da, db, Pa, Pb, Λ, Λ', hPa, hPb, hΛ, hΛ', hΛ_eq, hda_b, hΛ'_eq, hdb_b⟩
      have hφeq : φn n = truncatedState (TYPn n) (pn n) (en n) (fn n) := if_pos hnM0
      have hunit_of_maxEnt : ∀ (d : ℕ) (P : (Fin n → a) × (Fin n → b) → ℂ), IsMaxEntRep d P → IsUnitVec P := by
        rintro d P ⟨hd, eP, fP, _, heP, hfP, hP_eq⟩
        have hsum : ∑ _i : Fin d, (1 / (d : ℝ)) = 1 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, one_div]
          exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd))
        have htr : (partialTraceRight (pureState P)).trace = 1 := by
          simp only [Matrix.trace, Matrix.diag, partialTraceRight, Matrix.of_apply, pureState,
            Matrix.vecMulVec_apply, Pi.star_apply]
          have h1 : ∀ x y, P (x, y) * star (P (x, y)) =
              ∑ i : Fin d, ∑ j : Fin d, ((1 / (d : ℝ) : ℝ) : ℂ) *
                (eP i x * star (eP j x)) * (fP i y * star (fP j y)) := by
            intro x y
            rw [hP_eq x y, star_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
            simp only [star_mul', Complex.star_def, Complex.conj_ofReal]
            simp only [← Complex.star_def]
            have hsq : (Real.sqrt (1 / (d : ℝ)) : ℂ) * (Real.sqrt (1 / (d : ℝ)) : ℂ) =
                ((1 / (d : ℝ) : ℝ) : ℂ) := by
              rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
            calc (Real.sqrt (1 / (d : ℝ)) : ℂ) * eP i x * fP i y *
                  ((Real.sqrt (1 / (d : ℝ)) : ℂ) * star (eP j x) * star (fP j y))
              _ = ((Real.sqrt (1 / (d : ℝ)) : ℂ) * (Real.sqrt (1 / (d : ℝ)) : ℂ)) *
                    (eP i x * star (eP j x)) * (fP i y * star (fP j y)) := by ring
              _ = _ := by rw [hsq]
          simp_rw [h1]
          trans ∑ i : Fin d, ∑ j : Fin d, ((1 / (d : ℝ) : ℝ) : ℂ) *
              (∑ x, star (eP j x) * eP i x) * (∑ y, star (fP j y) * fP i y)
          · trans ∑ x, ∑ i : Fin d, ∑ j : Fin d, ∑ y,
                ((1 / (d : ℝ) : ℝ) : ℂ) * (eP i x * star (eP j x)) * (fP i y * star (fP j y))
            · refine Finset.sum_congr rfl fun x _ => ?_
              rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
            · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => ?_
              have hc : ∀ x y, ((1 / (d : ℝ) : ℝ) : ℂ) * (eP i x * star (eP j x)) * (fP i y * star (fP j y)) =
                  ((1 / (d : ℝ) : ℝ) : ℂ) * (star (eP j x) * eP i x) * (star (fP j y) * fP i y) := fun _ _ => by ring
              simp_rw [hc, ← Finset.mul_sum]
              rw [← Finset.sum_mul, ← Finset.mul_sum]
          · simp_rw [heP _ _, hfP _ _]
            have hdiag : ∀ i : Fin d,
                ∑ j : Fin d, ((1 / (d : ℝ) : ℝ) : ℂ) * (if j = i then (1 : ℂ) else 0) *
                  (if j = i then (1 : ℂ) else 0) = ((1 / (d : ℝ) : ℝ) : ℂ) := by
              intro i
              have : ∀ j : Fin d, ((1 / (d : ℝ) : ℝ) : ℂ) * (if j = i then (1 : ℂ) else 0) *
                  (if j = i then (1 : ℂ) else 0) = if j = i then ((1 / (d : ℝ) : ℝ) : ℂ) else 0 := by
                intro j; by_cases hij : j = i
                · subst hij; simp
                · simp [hij]
              simp_rw [this]; simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
            simp_rw [hdiag, ← Complex.ofReal_sum, hsum, Complex.ofReal_one]
        unfold IsUnitVec
        simp only [Matrix.trace, Matrix.diag, partialTraceRight, Matrix.of_apply, pureState,
          Matrix.vecMulVec_apply, Pi.star_apply] at htr
        rw [Fintype.sum_prod_type]
        have h2 : ∀ x y, P (x, y) * star (P (x, y)) = ((‖P (x, y)‖ ^ 2 : ℝ) : ℂ) := fun x y => by
          rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        simp_rw [h2, ← Complex.ofReal_sum] at htr
        exact_mod_cast htr
      have hPa_unit : IsUnitVec Pa := hunit_of_maxEnt da Pa hPa
      have hPb_unit : IsUnitVec Pb := hunit_of_maxEnt db Pb hPb
      have hlow : Real.logb 2 (da : ℝ) / (n : ℝ) ≤ E (pureState (φn n)) / (n : ℝ) := by
        rw [← h1 da Pa hPa]
        refine div_le_div_of_nonneg_right ?_ (le_of_lt hn_pos)
        rw [hφeq]
        exact h2 Λ (truncatedState (TYPn n) (pn n) (en n) (fn n)) Pa hΛ (hφeq ▸ hφn_unit n) hPa_unit hΛ_eq
      have hup : E (pureState (φn n)) / (n : ℝ) ≤ Real.logb 2 (db : ℝ) / (n : ℝ) := by
        rw [← h1 db Pb hPb]
        refine div_le_div_of_nonneg_right ?_ (le_of_lt hn_pos)
        rw [hφeq]
        exact h2 Λ' Pb (truncatedState (TYPn n) (pn n) (en n) (fn n)) hΛ' hPb_unit (hφeq ▸ hφn_unit n) hΛ'_eq
      rw [norm_norm, Real.norm_eq_abs, abs_le]
      rw [abs_lt] at hda_b hdb_b
      have h12 : 1 / (n : ℝ) ≤ 2 / (n : ℝ) := div_le_div_of_nonneg_right (by norm_num) (le_of_lt hn_pos)
      constructor <;> linarith
    -- Combine hdiff_tend and hφ_tend
    have hsum := hdiff_tend.add hφ_tend
    rw [zero_add] at hsum
    refine hsum.congr fun n => ?_
    ring

/-! ### Part 6: Equivalence (1) ↔ (2) via `lemma_10` and `lemma_11` -/

private lemma exists_LQCC_relabel {a b a' b' : Type}
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype a'] [DecidableEq a'] [Fintype b'] [DecidableEq b']
    (e : a ≃ a') (f : b ≃ b') :
    ∃ Λ : Matrix (a × b) (a × b) ℂ → Matrix (a' × b') (a' × b') ℂ,
      IsLQCC Λ ∧ ∀ σ, Λ σ = σ.submatrix (Prod.map e.symm f.symm) (Prod.map e.symm f.symm) := by
  let V : Unit → Fin 1 → Matrix a' a ℂ := fun _ _ => Matrix.of (fun x' x => if x' = e x then 1 else 0)
  let W : Unit × Fin 1 → Fin 1 → Matrix b' b ℂ := fun _ _ => Matrix.of (fun y' y => if y' = f y then 1 else 0)
  have hV : ∀ h : Unit, ∑ i : Fin 1, (V h i)ᴴ * V h i = 1 := by
    intro _
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, V]
    ext x₁ x₂
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply]
    have h1 : ∀ x' : a', star (if x' = e x₁ then (1 : ℂ) else 0) * (if x' = e x₂ then 1 else 0) =
        if x' = e x₁ then (if x₁ = x₂ then 1 else 0) else 0 := by
      intro x'; by_cases hx : x' = e x₁
      · rw [hx]; by_cases h12 : x₁ = x₂
        · subst h12; simp
        · simp [h12, e.injective.ne h12]
      · simp [hx]
    simp_rw [h1]; simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hW : ∀ h : Unit × Fin 1, ∑ j : Fin 1, (W h j)ᴴ * W h j = 1 := by
    intro _
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, W]
    ext y₁ y₂
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply]
    have h1 : ∀ y' : b', star (if y' = f y₁ then (1 : ℂ) else 0) * (if y' = f y₂ then 1 else 0) =
        if y' = f y₁ then (if y₁ = y₂ then 1 else 0) else 0 := by
      intro y'; by_cases hy : y' = f y₁
      · rw [hy]; by_cases h12 : y₁ = y₂
        · subst h12; simp
        · simp [h12, f.injective.ne h12]
      · simp [hy]
    simp_rw [h1]; simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  let K : (Unit × Fin 1) × Fin 1 → Matrix (a' × b') (a × b) ℂ :=
    fun t => ((1 : Matrix a' a' ℂ) ⊗ₖ W t.1 t.2) *
      ((V t.1.1 t.1.2 ⊗ₖ (1 : Matrix b b ℂ)) * (1 : Matrix (a × b) (a × b) ℂ))
  have hFam : LQCCFamily a b 1 a' b' ((Unit × Fin 1) × Fin 1) K :=
    LQCCFamily.round LQCCFamily.start 1 1 V W hV hW
  refine ⟨fun σ => ∑ t, K t * σ * (K t)ᴴ,
    ⟨1, (Unit × Fin 1) × Fin 1, inferInstance, K, Nat.zero_lt_one, hFam, fun _ => rfl⟩, ?_⟩
  have hK_e : ∀ (p : a' × b') (q : a × b),
      K (((), 0), 0) p q = if q = (e.symm p.1, f.symm p.2) then 1 else 0 := by
    intro p q
    simp only [K, Matrix.mul_one, Matrix.mul_apply, Matrix.kroneckerMap_apply,
      Matrix.one_apply, V, W, Matrix.of_apply]
    rw [Fintype.sum_prod_type]
    simp only [mul_ite, mul_one, mul_zero, Finset.mem_univ, ↓reduceIte, Finset.sum_ite_eq']
    have hiff : (p.1 = e q.1 ∧ p.2 = f q.2) ↔ q = (e.symm p.1, f.symm p.2) := by
      constructor
      · rintro ⟨h1, h2⟩; exact Prod.ext (e.eq_symm_apply.mpr h1.symm) (f.eq_symm_apply.mpr h2.symm)
      · intro h; rw [h]; simp
    by_cases h1 : p.1 = e q.1 <;> by_cases h2 : p.2 = f q.2
    · rw [if_pos h1, if_pos h2, if_pos (hiff.mp ⟨h1, h2⟩)]
    · rw [if_pos h1, if_neg h2, if_neg (fun h => h2 (hiff.mpr h).2)]
    · rw [if_neg h1, if_pos h2, if_neg (fun h => h1 (hiff.mpr h).1)]
    · rw [if_neg h1, if_neg h2, if_neg (fun h => h1 (hiff.mpr h).1)]
  intro σ
  dsimp only
  simp only [Fintype.sum_prod_type, Fintype.sum_unique, Fin.default_eq_zero]
  ext p₁ p₂
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply,
    hK_e, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hstar : ∀ z : a × b,
      star (if z = (e.symm p₂.1, f.symm p₂.2) then (1 : ℂ) else 0) =
        if z = (e.symm p₂.1, f.symm p₂.2) then 1 else 0 := fun z => by split_ifs <;> simp
  simp_rw [hstar]
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rfl

private lemma P4prime_to_P4_of_P2 (E : BipartiteFunctional) (h2 : P2 E) (h4p : P4prime E) : P4 E := by
  let E' : BipartiteFunctional := fun a b _ _ _ _ σ =>
    open Classical in if ∃ ψ : a × b → ℂ, IsUnitVec ψ ∧ σ = pureState ψ then E σ else 0
  have hE'_pure : ∀ ⦃a b : Type⦄ [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
      (ψ : a × b → ℂ), IsUnitVec ψ → E' (pureState ψ) = E (pureState ψ) := by
    intro a b _ _ _ _ ψ hψ
    classical
    simp only [E']
    exact if_pos ⟨ψ, hψ, rfl⟩
  have hLoc : LocallyInvariant E' := by
    intro a b a' b' _ _ _ _ _ _ _ _ e f ρ _
    classical
    let ρ' := ρ.submatrix (Prod.map e.symm f.symm) (Prod.map e.symm f.symm)
    have hiff : (∃ φ : a' × b' → ℂ, IsUnitVec φ ∧ ρ' = pureState φ) ↔
        (∃ ψ : a × b → ℂ, IsUnitVec ψ ∧ ρ = pureState ψ) := by
      constructor
      · rintro ⟨φ, hφ, hρ'⟩
        refine ⟨fun z => φ (e z.1, f z.2), ?_, ?_⟩
        · unfold IsUnitVec
          let eqv : a × b ≃ a' × b' := Equiv.prodCongr e f
          exact (eqv.sum_comp (fun z' => ‖φ z'‖ ^ 2)).trans hφ
        · ext ⟨x₁, y₁⟩ ⟨x₂, y₂⟩
          have h := congr_fun (congr_fun hρ' (e x₁, f y₁)) (e x₂, f y₂)
          simpa [ρ', pureState, Matrix.vecMulVec_apply] using h
      · rintro ⟨ψ, hψ, hρ⟩
        refine ⟨fun z' => ψ (e.symm z'.1, f.symm z'.2), ?_, ?_⟩
        · unfold IsUnitVec
          let eqv : a' × b' ≃ a × b := Equiv.prodCongr e.symm f.symm
          exact (eqv.sum_comp (fun z => ‖ψ z‖ ^ 2)).trans hψ
        · ext ⟨x₁, y₁⟩ ⟨x₂, y₂⟩
          simp [ρ', hρ, pureState, Matrix.vecMulVec_apply]
    by_cases hex : ∃ ψ : a × b → ℂ, IsUnitVec ψ ∧ ρ = pureState ψ
    · rcases hex with ⟨ψ, hψ, rfl⟩
      have hφ_unit : IsUnitVec (fun z' : a' × b' => ψ (e.symm z'.1, f.symm z'.2)) := by
        unfold IsUnitVec
        let eqv : a' × b' ≃ a × b := Equiv.prodCongr e.symm f.symm
        exact (eqv.sum_comp (fun z => ‖ψ z‖ ^ 2)).trans hψ
      have hρ'_eq : ρ' = pureState (fun z' : a' × b' => ψ (e.symm z'.1, f.symm z'.2)) := by
        ext ⟨x₁, y₁⟩ ⟨x₂, y₂⟩; simp [ρ', pureState, Matrix.vecMulVec_apply]
      change E' ρ' = E' (pureState ψ)
      rw [hρ'_eq, hE'_pure _ hφ_unit, hE'_pure _ hψ]
      rcases exists_LQCC_relabel e f with ⟨Λ₁, hΛ₁, hΛ₁_eq⟩
      rcases exists_LQCC_relabel e.symm f.symm with ⟨Λ₂, hΛ₂, hΛ₂_eq⟩
      have hle1 : E (pureState (fun z' : a' × b' => ψ (e.symm z'.1, f.symm z'.2))) ≤ E (pureState ψ) :=
        h2 Λ₁ ψ _ hΛ₁ hψ hφ_unit ((hΛ₁_eq (pureState ψ)).trans hρ'_eq)
      have hle2 : E (pureState ψ) ≤ E (pureState (fun z' : a' × b' => ψ (e.symm z'.1, f.symm z'.2))) := by
        refine h2 Λ₂ _ ψ hΛ₂ hφ_unit hψ ?_
        rw [hΛ₂_eq]
        ext ⟨x₁, y₁⟩ ⟨x₂, y₂⟩; simp [pureState, Matrix.vecMulVec_apply]
      exact le_antisymm hle1 hle2
    · have hnot' : ¬ ∃ φ : a' × b' → ℂ, IsUnitVec φ ∧ ρ' = pureState φ := fun h => hex (hiff.mp h)
      change E' ρ' = E' ρ
      simp only [E', if_neg hnot', if_neg hex]
  have h4p' : P4prime E' := by
    intro a b _ _ _ _ ψ ε hε hψ
    rcases h4p ψ ε hε hψ with ⟨N, hN, hbound⟩
    refine ⟨N, hN, fun n hn => ?_⟩
    rw [hE'_pure _ (isUnitVec_tensorPowVec hψ n), hE'_pure _ hψ]
    exact hbound n hn
  have h4' : P4 E' := (DHRUniq.lemma_10 E' hLoc).2.mp h4p'
  intro a b _ _ _ _ ψ n hn hψ
  have h := h4' ψ n hn hψ
  rwa [hE'_pure _ (isUnitVec_tensorPowVec hψ n), hE'_pure _ hψ] at h

/-! ### Part 7: Main Theorem (`DHRUniq.uniqueness_theorem`) -/

theorem solution (E : BipartiteFunctional) :
    ((P1prime E ∧ P2 E ∧ P3 E ∧ P4prime E) ↔ (P0 E ∧ P1 E ∧ P2 E ∧ P3 E ∧ P4 E)) ∧
    ((P0 E ∧ P1 E ∧ P2 E ∧ P3 E ∧ P4 E) ↔
      ∀ ⦃a b : Type⦄ [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] (ψ : a × b → ℂ),
        IsUnitVec ψ → E (pureState ψ) = entEntropy ψ) ∧
    (P0 E ∧ P1 E ∧ P2 E ∧ P3 E →
      P5dprime E ∧
        ∀ ⦃a b : Type⦄ [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] (ψ : a × b → ℂ),
          IsUnitVec ψ →
          Tendsto (fun n : ℕ => E (pureState (tensorPowVec ψ n)) / n) atTop
            (𝓝 (entEntropy ψ))) := by
  have hPart3 : P0 E ∧ P1 E ∧ P2 E ∧ P3 E →
      P5dprime E ∧
        ∀ ⦃a b : Type⦄ [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] (ψ : a × b → ℂ),
          IsUnitVec ψ →
          Tendsto (fun n : ℕ => E (pureState (tensorPowVec ψ n)) / n) atTop
            (𝓝 (entEntropy ψ)) := by
    rintro ⟨h0, h1, h2, h3⟩
    have htend : ∀ ⦃a b : Type⦄ [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
        (ψ : a × b → ℂ), IsUnitVec ψ →
        Tendsto (fun n : ℕ => E (pureState (tensorPowVec ψ n)) / n) atTop (𝓝 (entEntropy ψ)) :=
      fun a b _ _ _ _ ψ hψ => tendsto_entEntropy_of_axioms E h0 h1 h2 h3 ψ hψ
    exact ⟨fun a b _ _ _ _ ψ hψ => ⟨entEntropy ψ, htend ψ hψ⟩, htend⟩
  refine ⟨?_, ?_, hPart3⟩
  · -- Conjunct 1: (1) ↔ (2)
    constructor
    · rintro ⟨h1p, h2, h3, h4p⟩
      have h4 : P4 E := P4prime_to_P4_of_P2 E h2 h4p
      have h01 := (DHRUniq.lemma_11 E h1p h2 h4).1
      exact ⟨h01.1, h01.2, h2, h3, h4⟩
    · rintro ⟨_, h1, h2, h3, h4⟩
      refine ⟨?_, h2, h3, ?_⟩
      · unfold P1prime
        have hrep : IsMaxEntRep 2 (psiPlus 2) := by
          refine ⟨by norm_num, fun i x => if x = i then 1 else 0, fun i y => if y = i then 1 else 0,
            fun _ => by positivity, ?_, ?_, ?_⟩
          · intro i j; by_cases h : i = j
            · subst h; simp
            · simp [h, Ne.symm h]
          · intro i j; by_cases h : i = j
            · subst h; simp
            · simp [h, Ne.symm h]
          · intro x y
            simp only [psiPlus, mul_ite, mul_one, mul_zero, one_div, Real.sqrt_inv]
            by_cases h : x = y
            · subst h; simp
            · simp [h]
        rw [h1 2 (psiPlus 2) hrep]
        norm_num
      · intro a b _ _ _ _ ψ ε hε hψ
        refine ⟨1, zero_lt_one, fun n hn => ?_⟩
        rw [h4 ψ n hn hψ]
        constructor <;> linarith
  · -- Conjunct 2: (2) ↔ (3)
    constructor
    · rintro ⟨h0, h1, h2, h3, h4⟩ a b _ _ _ _ ψ hψ
      have htend := (hPart3 ⟨h0, h1, h2, h3⟩).2 ψ hψ
      have hconst : Tendsto (fun n : ℕ => E (pureState (tensorPowVec ψ n)) / (n : ℝ))
          atTop (𝓝 (E (pureState ψ))) := by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [Filter.eventually_ge_atTop 1] with n hn
        exact (h4 ψ n hn hψ).symm
      exact tendsto_nhds_unique hconst htend
    · intro hE
      exact entEntropy_satisfies_all E hE
