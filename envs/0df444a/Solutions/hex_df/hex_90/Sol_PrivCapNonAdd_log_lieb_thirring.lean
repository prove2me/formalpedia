-- Prove2me | solution 1 for PrivCapNonAdd.log_lieb_thirring
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-13T19:15:43.600781+00:00
-- url     : https://prove2.me/submissions/b75d7576-58f5-4bfa-b112-a09908850f12

import Mathlib

open Matrix Filter Topology
open scoped ComplexOrder

/-!
# Proof of `PrivCapNonAdd.log_lieb_thirring`

Logarithmic Lieb--Thirring inequality: for finite-dimensional complex matrices `A ≥ 0` and `B > 0`,
letting `X = √A B √A`,
`Tr(X log X) ≤ Tr((A log A) B) + Tr(A B log B)`.

Proof outline:
1. Spectral/CFC helper `cfc_conj_diag`.
2. Elementary midpoint/dyadic proof of the Löwner--Heinz theorem (`0 < A ≤ B → A^s ≤ B^s` for `s ∈ [0, 1]`).
3. Compound matrices `C_k(A)` and the Cauchy--Binet formula `C_k(A B) = C_k(A) C_k(B)`.
4. Top-eigenvalue Araki inequality and Weyl's Abel-summation log-majorization lemma, yielding the
   Araki--Lieb--Thirring inequality `Tr((A^{1/2} B A^{1/2})^r) ≤ Tr(A^r B^r)` for `A, B > 0`, `r ≥ 1`.
5. Differentiating at `r = 1` gives `Tr(X log X) ≤ Tr((A log A) B) + Tr(A B log B)` for `A, B > 0`.
6. Continuity of `X ↦ Tr(X log X)` on PSD matrices (Weierstrass approximation) extends `A > 0` to `A ≥ 0`.
-/

private lemma unitary_mul_conjTranspose {α : Type} [Fintype α] [DecidableEq α]
    {U : Matrix α α ℂ} (hU : U ∈ Matrix.unitaryGroup α ℂ) : U * Uᴴ = 1 := by
  simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hU

private lemma unitary_conjTranspose_mul {α : Type} [Fintype α] [DecidableEq α]
    {U : Matrix α α ℂ} (hU : U ∈ Matrix.unitaryGroup α ℂ) : Uᴴ * U = 1 := by
  simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU

private lemma posSemidef_add_posDef {α : Type} [Fintype α] [DecidableEq α]
    {A B : Matrix α α ℂ} (hA : A.PosSemidef) (hB : B.PosDef) : (A + B).PosDef := by
  refine ⟨hA.isHermitian.add hB.isHermitian, @fun x hx => ?_⟩
  have h1 := hA.2 x
  have h2 := hB.2 hx
  have heq : (x.sum fun i xi => x.sum fun j xj => star xi * (A + B) i j * xj) =
      (x.sum fun i xi => x.sum fun j xj => star xi * A i j * xj) +
      (x.sum fun i xi => x.sum fun j xj => star xi * B i j * xj) := by
    simp only [Finsupp.sum, Matrix.add_apply, mul_add, add_mul, Finset.sum_add_distrib]
  rw [heq]; exact add_pos_of_nonneg_of_pos h1 h2

private lemma herm_spectral {α : Type} [Fintype α] [DecidableEq α]
    {A : Matrix α α ℂ} (hA : A.IsHermitian) :
    A = (hA.eigenvectorUnitary : Matrix α α ℂ) *
      Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)) *
      (hA.eigenvectorUnitary : Matrix α α ℂ)ᴴ := by
  simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def]
    using hA.spectral_theorem

private lemma inner_eigenvector_eq_zero {α : Type} [Fintype α] [DecidableEq α]
    {A : Matrix α α ℂ} (hA : A.IsHermitian) {v : EuclideanSpace ℂ α} {μ : ℝ}
    (hv : A *ᵥ v.ofLp = (μ : ℂ) • v.ofLp) {k : α} (hk : hA.eigenvalues k ≠ μ) :
    hA.eigenvectorBasis.repr v k = 0 := by
  rw [OrthonormalBasis.repr_apply_apply]
  have hL : inner ℂ (hA.eigenvectorBasis k) (WithLp.toLp 2 (A *ᵥ v.ofLp)) =
      (μ : ℂ) * inner ℂ (hA.eigenvectorBasis k) v := by
    rw [hv]; exact inner_smul_right _ _ _
  have hself : inner ℂ (hA.eigenvectorBasis k) (WithLp.toLp 2 (A *ᵥ v.ofLp)) =
      inner ℂ (WithLp.toLp 2 (A *ᵥ (hA.eigenvectorBasis k).ofLp)) v := by
    simp only [EuclideanSpace.inner_eq_star_dotProduct]
    change (A *ᵥ v.ofLp) ⬝ᵥ star (hA.eigenvectorBasis k).ofLp =
      v.ofLp ⬝ᵥ star (A *ᵥ (hA.eigenvectorBasis k).ofLp)
    have hstar : star (A *ᵥ (hA.eigenvectorBasis k).ofLp) =
        star (hA.eigenvectorBasis k).ofLp ᵥ* A := by
      ext x; simp only [Pi.star_apply, Matrix.mulVec, Matrix.vecMul, dotProduct, star_sum, star_mul]
      refine Finset.sum_congr rfl fun y _ => ?_
      have hhy := congr_fun (congr_fun hA.eq y) x
      simp only [Matrix.conjTranspose_apply] at hhy; rw [hhy, mul_comm]
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← hstar, dotProduct_comm]
  have hR : inner ℂ (hA.eigenvectorBasis k) (WithLp.toLp 2 (A *ᵥ v.ofLp)) =
      (hA.eigenvalues k : ℂ) * inner ℂ (hA.eigenvectorBasis k) v := by
    rw [hself]
    have heq : WithLp.toLp 2 (A *ᵥ (hA.eigenvectorBasis k).ofLp) =
        (hA.eigenvalues k : ℂ) • hA.eigenvectorBasis k := by
      ext x; simpa [RCLike.ofReal_eq_complex_ofReal] using congr_fun (hA.mulVec_eigenvectorBasis k) x
    rw [heq, inner_smul_left]; simp
  have hsub : inner ℂ (hA.eigenvectorBasis k) v * ((hA.eigenvalues k : ℂ) - (μ : ℂ)) = 0 := by
    linear_combination hR.symm.trans hL
  exact (mul_eq_zero.mp hsub).resolve_right fun hc => hk (Complex.ofReal_injective (sub_eq_zero.mp hc))

private lemma cfc_mulVec_of_eig {α : Type} [Fintype α] [DecidableEq α]
    {A : Matrix α α ℂ} (hA : A.IsHermitian) (f : ℝ → ℝ) {v : α → ℂ} {μ : ℝ}
    (hv : A *ᵥ v = (μ : ℂ) • v) :
    cfc f A *ᵥ v = (f μ : ℂ) • v := by
  let w : EuclideanSpace ℂ α := WithLp.toLp 2 v
  have hcfc_eb : ∀ k, cfc f A *ᵥ (hA.eigenvectorBasis k).ofLp =
      (f (hA.eigenvalues k) : ℂ) • (hA.eigenvectorBasis k).ofLp := fun k => by
    rw [hA.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
    simp only [Matrix.star_eq_conjTranspose, ← Matrix.mulVec_mulVec]
    have hu : (hA.eigenvectorUnitary : Matrix α α ℂ)ᴴ *ᵥ (hA.eigenvectorBasis k).ofLp = Pi.single k 1 := by
      ext r
      have := congr_fun (congr_fun (unitary_conjTranspose_mul hA.eigenvectorUnitary.2) r) k
      simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.one_apply, Pi.single_apply, eq_comm] using this
    rw [hu]; ext r
    simp only [Matrix.mulVec, dotProduct, Function.comp_def, RCLike.ofReal_eq_complex_ofReal,
      Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte, Pi.smul_apply, smul_eq_mul, Matrix.diagonal_apply]
    rw [mul_comm]; rfl
  have hw : w.ofLp = ∑ k, hA.eigenvectorBasis.repr w k • (hA.eigenvectorBasis k).ofLp := by
    ext x; simpa using congr_fun (congr_arg WithLp.ofLp (hA.eigenvectorBasis.sum_repr w).symm) x
  calc cfc f A *ᵥ v = cfc f A *ᵥ w.ofLp := rfl
    _ = ∑ k, hA.eigenvectorBasis.repr w k • (cfc f A *ᵥ (hA.eigenvectorBasis k).ofLp) := by
        rw [hw, Matrix.mulVec_sum]; exact Finset.sum_congr rfl fun k _ => Matrix.mulVec_smul _ _ _
    _ = ∑ k, hA.eigenvectorBasis.repr w k • ((f μ : ℂ) • (hA.eigenvectorBasis k).ofLp) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        by_cases hk : hA.eigenvalues k = μ
        · rw [hcfc_eb k, hk]
        · rw [inner_eigenvector_eq_zero hA hv hk, zero_smul, zero_smul]
    _ = (f μ : ℂ) • w.ofLp := by
        rw [hw, Finset.smul_sum]; exact Finset.sum_congr rfl fun k _ => smul_comm _ _ _
    _ = (f μ : ℂ) • v := rfl

private lemma cfc_conj_diag {α : Type} [Fintype α] [DecidableEq α]
    (U : Matrix α α ℂ) (hU : U ∈ Matrix.unitaryGroup α ℂ) (d : α → ℝ) (f : ℝ → ℝ) :
    cfc f (U * Matrix.diagonal (fun i => (d i : ℂ)) * Uᴴ) =
      U * Matrix.diagonal (fun i => (f (d i) : ℂ)) * Uᴴ := by
  let A : Matrix α α ℂ := U * Matrix.diagonal (fun i => (d i : ℂ)) * Uᴴ
  have hUhU : Uᴴ * U = 1 := unitary_conjTranspose_mul hU
  have hUUh : U * Uᴴ = 1 := unitary_mul_conjTranspose hU
  have hA : A.IsHermitian := by
    rw [Matrix.IsHermitian]
    simp only [A, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    congr 2; ext i j; by_cases h : i = j
    · subst h; simp
    · simp [h, Ne.symm h, Matrix.conjTranspose_apply]
  have hcol : ∀ j, cfc f A *ᵥ (fun i => U i j) = (f (d j) : ℂ) • (fun i => U i j) := fun j => by
    refine cfc_mulVec_of_eig hA f ?_
    simp only [A, ← Matrix.mulVec_mulVec]
    have hu : Uᴴ *ᵥ (fun i => U i j) = Pi.single j 1 := by
      ext r
      have := congr_fun (congr_fun hUhU r) j
      simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.one_apply, Pi.single_apply, eq_comm] using this
    rw [hu]; ext r
    simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Pi.smul_apply, smul_eq_mul,
      Matrix.diagonal_apply]
    exact mul_comm _ _
  have heqU : cfc f A * U = U * Matrix.diagonal (fun i => (f (d i) : ℂ)) := by
    ext i j
    have h1 := congr_fun (hcol j) i
    have h2 : (U * Matrix.diagonal (fun k => (f (d k) : ℂ))) i j = (f (d j) : ℂ) * U i j := by
      simp only [Matrix.mul_apply, Matrix.diagonal_apply]
      rw [Finset.sum_eq_single j]; · simp [mul_comm]
      · intro k _ hk; simp [hk]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    rw [h2]; exact h1
  calc cfc f A = cfc f A * U * Uᴴ := by rw [Matrix.mul_assoc, hUUh, Matrix.mul_one]
    _ = U * Matrix.diagonal (fun i => (f (d i) : ℂ)) * Uᴴ := by rw [heqU]

private lemma trace_conj_diag_mul {α : Type} [Fintype α] [DecidableEq α]
    (U V : Matrix α α ℂ) (f g : α → ℝ) :
    (Matrix.trace ((U * Matrix.diagonal (fun i => (f i : ℂ)) * Uᴴ) *
      (V * Matrix.diagonal (fun j => (g j : ℂ)) * Vᴴ))).re =
    ∑ i, ∑ j, ‖(Uᴴ * V) i j‖ ^ 2 * (f i * g j) := by
  let W : Matrix α α ℂ := Uᴴ * V
  have htrC : Matrix.trace ((U * Matrix.diagonal (fun i => (f i : ℂ)) * Uᴴ) *
        (V * Matrix.diagonal (fun j => (g j : ℂ)) * Vᴴ)) =
      ∑ i, ∑ j, ((‖W i j‖ ^ 2 * (f i * g j) : ℝ) : ℂ) := by
    have hcyc : Matrix.trace ((U * Matrix.diagonal (fun i => (f i : ℂ)) * Uᴴ) *
          (V * Matrix.diagonal (fun j => (g j : ℂ)) * Vᴴ)) =
        Matrix.trace (Matrix.diagonal (fun i => (f i : ℂ)) * W *
          Matrix.diagonal (fun j => (g j : ℂ)) * Wᴴ) := by
      have h1 : (U * Matrix.diagonal (fun i => (f i : ℂ)) * Uᴴ) *
            (V * Matrix.diagonal (fun j => (g j : ℂ)) * Vᴴ) =
          U * (Matrix.diagonal (fun i => (f i : ℂ)) * W * Matrix.diagonal (fun j => (g j : ℂ)) * Vᴴ) := by
        simp only [W, Matrix.mul_assoc]
      rw [h1, Matrix.trace_mul_comm]
      simp only [W, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [hcyc]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    trans ∑ j, ((f i : ℂ) * W i j * (g j : ℂ)) * star (W i j)
    · refine Finset.sum_congr rfl fun j _ => ?_
      congr 1; rw [Finset.sum_eq_single j]
      · rw [Finset.sum_eq_single i]; · simp
        · intro k _ hk; simp [Ne.symm hk]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      · intro k _ hk; simp [hk]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    · refine Finset.sum_congr rfl fun j _ => ?_
      have hsq : W i j * star (W i j) = ((‖W i j‖ ^ 2 : ℝ) : ℂ) := by
        rw [RCLike.star_def, Complex.mul_conj, ← Complex.sq_norm]
      calc ((f i : ℂ) * W i j * (g j : ℂ)) * star (W i j)
          = (W i j * star (W i j)) * ((f i : ℂ) * (g j : ℂ)) := by ring
        _ = ((‖W i j‖ ^ 2 : ℝ) : ℂ) * ((f i : ℂ) * (g j : ℂ)) := by rw [hsq]
        _ = ((‖W i j‖ ^ 2 * (f i * g j) : ℝ) : ℂ) := by push_cast; ring
  rw [htrC]; simp only [Complex.re_sum, Complex.ofReal_re]; rfl

private lemma finsupp_quad_eq_sum {α : Type} [Fintype α] (M : Matrix α α ℂ) (x : α →₀ ℂ) :
    (x.sum fun i xi => x.sum fun j xj => star xi * M i j * xj) =
      star (x : α → ℂ) ⬝ᵥ M *ᵥ (x : α → ℂ) := by
  rw [Finsupp.sum_fintype _ _ (fun _ => by simp)]
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finsupp.sum_fintype _ _ (fun _ => by simp)]
  exact Finset.sum_congr rfl fun j _ => by ring

private lemma posSemidef_iff_dot {α : Type} [Fintype α] [DecidableEq α] (M : Matrix α α ℂ) :
    M.PosSemidef ↔ M.IsHermitian ∧ ∀ v : α → ℂ, 0 ≤ star v ⬝ᵥ M *ᵥ v := by
  constructor
  · intro hM; refine ⟨hM.isHermitian, fun v => ?_⟩
    let x : α →₀ ℂ := Finsupp.equivFunOnFinite.symm v
    have hq := hM.2 x; rw [finsupp_quad_eq_sum] at hq; exact hq
  · rintro ⟨hH, hq⟩; refine ⟨hH, fun x => ?_⟩; rw [finsupp_quad_eq_sum]; exact hq x

private lemma posDef_iff_dot {α : Type} [Fintype α] [DecidableEq α] (M : Matrix α α ℂ) :
    M.PosDef ↔ M.IsHermitian ∧ ∀ v : α → ℂ, v ≠ 0 → 0 < star v ⬝ᵥ M *ᵥ v := by
  constructor
  · intro hM; refine ⟨hM.isHermitian, fun v hv => ?_⟩
    let x : α →₀ ℂ := Finsupp.equivFunOnFinite.symm v
    have hx : x ≠ 0 := fun h => hv (by ext i; simpa [x] using DFunLike.congr_fun h i)
    have hq := hM.2 hx; rw [finsupp_quad_eq_sum] at hq; exact hq
  · rintro ⟨hH, hq⟩; refine ⟨hH, @fun x hx => ?_⟩
    rw [finsupp_quad_eq_sum]; exact hq x (fun hv => hx (by ext i; exact congr_fun hv i))

private lemma star_mulVec_eq_vecMul_conjTranspose {α : Type} [Fintype α]
    (A : Matrix α α ℂ) (v : α → ℂ) : star (A *ᵥ v) = star v ᵥ* Aᴴ := by
  ext i
  simp only [Pi.star_apply, Matrix.mulVec, Matrix.vecMul, dotProduct, Matrix.conjTranspose_apply,
    star_sum, star_mul, mul_comm]

private lemma posDef_mul_mul_conjTranspose {α : Type} [Fintype α] [DecidableEq α]
    {A B : Matrix α α ℂ} (hB : B.PosDef) (hA : ∀ v : α → ℂ, Aᴴ *ᵥ v = 0 → v = 0) :
    (A * B * Aᴴ).PosDef := by
  rw [posDef_iff_dot] at hB ⊢
  refine ⟨by rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, hB.1.eq, Matrix.mul_assoc], fun v hv => ?_⟩
  have heq : star v ⬝ᵥ (A * B * Aᴴ) *ᵥ v = star (Aᴴ *ᵥ v) ⬝ᵥ B *ᵥ (Aᴴ *ᵥ v) := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      star_mulVec_eq_vecMul_conjTranspose, Matrix.conjTranspose_conjTranspose]
  rw [heq]; exact hB.2 (Aᴴ *ᵥ v) (fun h => hv (hA v h))

private noncomputable def matRpow {α : Type} [Fintype α] [DecidableEq α]
    (A : Matrix α α ℂ) (r : ℝ) : Matrix α α ℂ :=
  cfc (fun x : ℝ => if 0 < x then x ^ r else 0) A

private noncomputable def matLog {α : Type} [Fintype α] [DecidableEq α]
    (A : Matrix α α ℂ) : Matrix α α ℂ :=
  cfc Real.log A

private lemma matRpow_eq_conj_diag {α : Type} [Fintype α] [DecidableEq α]
    {A : Matrix α α ℂ} (hA : A.PosDef) (r : ℝ) :
    matRpow A r = (hA.isHermitian.eigenvectorUnitary : Matrix α α ℂ) *
      Matrix.diagonal (fun i => ((hA.isHermitian.eigenvalues i ^ r : ℝ) : ℂ)) *
      (hA.isHermitian.eigenvectorUnitary : Matrix α α ℂ)ᴴ := by
  unfold matRpow; conv_lhs => rw [herm_spectral hA.isHermitian]
  rw [cfc_conj_diag _ hA.isHermitian.eigenvectorUnitary.2]
  congr 2; congr 1; funext i; simp [hA.eigenvalues_pos i]

private lemma matLog_eq_conj_diag {α : Type} [Fintype α] [DecidableEq α]
    {A : Matrix α α ℂ} (hA : A.PosDef) :
    matLog A = (hA.isHermitian.eigenvectorUnitary : Matrix α α ℂ) *
      Matrix.diagonal (fun i => ((Real.log (hA.isHermitian.eigenvalues i) : ℝ) : ℂ)) *
      (hA.isHermitian.eigenvectorUnitary : Matrix α α ℂ)ᴴ := by
  unfold matLog; conv_lhs => rw [herm_spectral hA.isHermitian]
  exact cfc_conj_diag _ hA.isHermitian.eigenvectorUnitary.2 _ _

private lemma posDef_matRpow {α : Type} [Fintype α] [DecidableEq α]
    {A : Matrix α α ℂ} (hA : A.PosDef) (r : ℝ) : (matRpow A r).PosDef := by
  rw [matRpow_eq_conj_diag hA r]
  have hd : (Matrix.diagonal fun i => ((hA.isHermitian.eigenvalues i ^ r : ℝ) : ℂ)).PosDef := by
    rw [Matrix.posDef_diagonal_iff]; intro i; exact_mod_cast Real.rpow_pos_of_pos (hA.eigenvalues_pos i) r
  exact posDef_mul_mul_conjTranspose hd fun v hv => by
    have := congr_arg ((hA.isHermitian.eigenvectorUnitary : Matrix α α ℂ) *ᵥ ·) hv
    simpa [Matrix.mulVec_mulVec, unitary_mul_conjTranspose hA.isHermitian.eigenvectorUnitary.2] using this

private lemma matRpow_zero {α : Type} [Fintype α] [DecidableEq α]
    {A : Matrix α α ℂ} (hA : A.PosDef) : matRpow A 0 = 1 := by
  rw [matRpow_eq_conj_diag hA 0]
  have hd : Matrix.diagonal (fun i : α => ((hA.isHermitian.eigenvalues i ^ (0 : ℝ) : ℝ) : ℂ)) = 1 := by
    simp [Matrix.diagonal_one]
  rw [hd, Matrix.mul_one, unitary_mul_conjTranspose hA.isHermitian.eigenvectorUnitary.2]

private lemma matRpow_one {α : Type} [Fintype α] [DecidableEq α]
    {A : Matrix α α ℂ} (hA : A.PosDef) : matRpow A 1 = A := by
  rw [matRpow_eq_conj_diag hA 1]; simpa using (herm_spectral hA.isHermitian).symm

private lemma matRpow_add {α : Type} [Fintype α] [DecidableEq α]
    {A : Matrix α α ℂ} (hA : A.PosDef) (r s : ℝ) :
    matRpow A (r + s) = matRpow A r * matRpow A s := by
  rw [matRpow_eq_conj_diag hA (r + s), matRpow_eq_conj_diag hA r, matRpow_eq_conj_diag hA s]
  let U : Matrix α α ℂ := hA.isHermitian.eigenvectorUnitary
  have hUhU : Uᴴ * U = 1 := unitary_conjTranspose_mul hA.isHermitian.eigenvectorUnitary.2
  calc U * Matrix.diagonal (fun i => ((hA.isHermitian.eigenvalues i ^ (r + s) : ℝ) : ℂ)) * Uᴴ
      = U * (Matrix.diagonal (fun i => ((hA.isHermitian.eigenvalues i ^ r : ℝ) : ℂ)) *
          Matrix.diagonal (fun i => ((hA.isHermitian.eigenvalues i ^ s : ℝ) : ℂ))) * Uᴴ := by
        rw [Matrix.diagonal_mul_diagonal]; congr 2; ext i j
        by_cases h : i = j
        · subst h; simp only [Matrix.diagonal_apply_eq]; norm_cast; exact Real.rpow_add (hA.eigenvalues_pos i) r s
        · simp [h]
    _ = _ := by simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Uᴴ U, hUhU, Matrix.one_mul]

private lemma matRpow_mul_neg {α : Type} [Fintype α] [DecidableEq α]
    {A : Matrix α α ℂ} (hA : A.PosDef) (r : ℝ) :
    matRpow A r * matRpow A (-r) = 1 := by
  rw [← matRpow_add hA, add_neg_cancel, matRpow_zero hA]

private lemma matRpow_rpow {α : Type} [Fintype α] [DecidableEq α]
    {A : Matrix α α ℂ} (hA : A.PosDef) (r s : ℝ) :
    matRpow (matRpow A r) s = matRpow A (r * s) := by
  unfold matRpow
  conv_lhs => rw [show cfc (fun x : ℝ => if 0 < x then x ^ r else 0) A =
    (hA.isHermitian.eigenvectorUnitary : Matrix α α ℂ) *
      Matrix.diagonal (fun i => ((hA.isHermitian.eigenvalues i ^ r : ℝ) : ℂ)) *
      (hA.isHermitian.eigenvectorUnitary : Matrix α α ℂ)ᴴ from matRpow_eq_conj_diag hA r]
  rw [cfc_conj_diag _ hA.isHermitian.eigenvectorUnitary.2]
  conv_rhs => rw [herm_spectral hA.isHermitian]
  rw [cfc_conj_diag _ hA.isHermitian.eigenvectorUnitary.2]
  congr 2; congr 1; funext i
  simp only [Real.rpow_pos_of_pos (hA.eigenvalues_pos i) r, hA.eigenvalues_pos i, ↓reduceIte]
  norm_cast; exact (Real.rpow_mul (hA.eigenvalues_pos i).le r s).symm

private lemma matRpow_smul {α : Type} [Fintype α] [DecidableEq α]
    {A : Matrix α α ℂ} (hA : A.PosDef) {t : ℝ} (ht : 0 < t) (s : ℝ) :
    matRpow ((t : ℂ) • A) s = ((t ^ s : ℝ) : ℂ) • matRpow A s := by
  have hspec : (t : ℂ) • A = (hA.isHermitian.eigenvectorUnitary : Matrix α α ℂ) *
      Matrix.diagonal (fun i => ((t * hA.isHermitian.eigenvalues i : ℝ) : ℂ)) *
      (hA.isHermitian.eigenvectorUnitary : Matrix α α ℂ)ᴴ := by
    conv_lhs => rw [herm_spectral hA.isHermitian]
    rw [← Matrix.smul_mul, ← Matrix.mul_smul]
    congr 2; ext i j; by_cases h : i = j <;> simp [h]
  unfold matRpow
  rw [hspec, cfc_conj_diag _ hA.isHermitian.eigenvectorUnitary.2]
  rw [show cfc (fun x : ℝ => if 0 < x then x ^ s else 0) A =
    (hA.isHermitian.eigenvectorUnitary : Matrix α α ℂ) *
      Matrix.diagonal (fun i => ((hA.isHermitian.eigenvalues i ^ s : ℝ) : ℂ)) *
      (hA.isHermitian.eigenvectorUnitary : Matrix α α ℂ)ᴴ from matRpow_eq_conj_diag hA s]
  rw [← Matrix.smul_mul, ← Matrix.mul_smul]
  congr 2; ext i j; by_cases h : i = j
  · subst h
    simp only [Matrix.diagonal_apply_eq, Matrix.smul_apply, smul_eq_mul,
      mul_pos ht (hA.eigenvalues_pos i), ↓reduceIte]
    norm_cast; exact Real.mul_rpow ht.le (hA.eigenvalues_pos i).le
  · simp [h]

private lemma posDef_conj_posDef {α : Type} [Fintype α] [DecidableEq α]
    {A B : Matrix α α ℂ} (hA : A.PosDef) (hB : B.PosDef) :
    (A * B * Aᴴ).PosDef :=
  posDef_mul_mul_conjTranspose hB fun v hv => by
    rw [hA.isHermitian.eq] at hv
    have hinv : matRpow A (-1) * A = 1 := by
      conv_lhs => arg 2; rw [← matRpow_one hA]
      rw [← matRpow_add hA, neg_add_cancel, matRpow_zero hA]
    have := congr_arg (matRpow A (-1) *ᵥ ·) hv
    simpa [Matrix.mulVec_mulVec, hinv] using this

/-! ## Löwner–Heinz theorem (`0 < A ≤ B → A^s ≤ B^s` for `s ∈ [0, 1]`) -/

private noncomputable def vecNormSq {α : Type} [Fintype α] (v : α → ℂ) : ℝ := ∑ i, ‖v i‖ ^ 2

private lemma vecNormSq_eq_dot {α : Type} [Fintype α] (v : α → ℂ) :
    (star v ⬝ᵥ v).re = vecNormSq v := by
  simp only [dotProduct, Pi.star_apply, Complex.re_sum, vecNormSq]
  refine Finset.sum_congr rfl fun i _ => ?_
  have : star (v i) * v i = ((‖v i‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_comm, RCLike.star_def, Complex.mul_conj, ← Complex.sq_norm]
  rw [this, Complex.ofReal_re]

private lemma vecNormSq_pos_of_ne_zero {α : Type} [Fintype α] {v : α → ℂ} (hv : v ≠ 0) :
    0 < vecNormSq v := by
  have hex : ∃ i, v i ≠ 0 := by by_contra h; push Not at h; exact hv (funext h)
  obtain ⟨i0, hi0⟩ := hex; unfold vecNormSq
  exact lt_of_lt_of_le (sq_pos_of_pos (norm_pos_iff.mpr hi0))
    (Finset.single_le_sum (fun i _ => sq_nonneg ‖v i‖) (Finset.mem_univ i0))

private lemma loewner_iff_mulVec_norm {α : Type} [Fintype α] [DecidableEq α]
    {A B : Matrix α α ℂ} (hA : A.PosDef) (hB : B.PosDef) :
    (B - A).PosSemidef ↔
      ∀ v : α → ℂ, vecNormSq ((matRpow A (1 / 2) * matRpow B (-(1 / 2))) *ᵥ v) ≤ vecNormSq v := by
  have hAh : (matRpow A (1 / 2))ᴴ = matRpow A (1 / 2) := (posDef_matRpow hA _).isHermitian.eq
  have hBh : (matRpow B (-(1 / 2)))ᴴ = matRpow B (-(1 / 2)) := (posDef_matRpow hB _).isHermitian.eq
  have hA1 : matRpow A (1 / 2) * matRpow A (1 / 2) = A := by
    rw [← matRpow_add hA]; norm_num; exact matRpow_one hA
  have hBinv : matRpow B (-(1 / 2)) * B * matRpow B (-(1 / 2)) = 1 := by
    conv_lhs => arg 1; arg 2; rw [← matRpow_one hB]
    rw [← matRpow_add hB, ← matRpow_add hB]; norm_num; exact matRpow_zero hB
  have hT_eq : (matRpow A (1 / 2) * matRpow B (-(1 / 2)))ᴴ *
      (matRpow A (1 / 2) * matRpow B (-(1 / 2))) = matRpow B (-(1 / 2)) * A * matRpow B (-(1 / 2)) := by
    rw [Matrix.conjTranspose_mul, hAh, hBh]
    calc _ = matRpow B (-(1 / 2)) * (matRpow A (1 / 2) * matRpow A (1 / 2)) * matRpow B (-(1 / 2)) := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [hA1]
  have hquad : ∀ v : α → ℂ,
      vecNormSq v - vecNormSq ((matRpow A (1 / 2) * matRpow B (-(1 / 2))) *ᵥ v) =
      (star (matRpow B (-(1 / 2)) *ᵥ v) ⬝ᵥ (B - A) *ᵥ (matRpow B (-(1 / 2)) *ᵥ v)).re := fun v => by
    let T := matRpow A (1 / 2) * matRpow B (-(1 / 2))
    have hTv : vecNormSq (T *ᵥ v) = (star v ⬝ᵥ (Tᴴ * T) *ᵥ v).re := by
      rw [← vecNormSq_eq_dot, star_mulVec_eq_vecMul_conjTranspose, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
    have hdiff_mat : (1 : Matrix α α ℂ) - Tᴴ * T = matRpow B (-(1 / 2)) * (B - A) * matRpow B (-(1 / 2)) := by
      rw [Matrix.mul_sub, Matrix.sub_mul, hBinv, hT_eq]
    have h1 : (star v ⬝ᵥ ((1 : Matrix α α ℂ) - Tᴴ * T) *ᵥ v).re = vecNormSq v - vecNormSq (T *ᵥ v) := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, Complex.sub_re, vecNormSq_eq_dot, hTv]
    have h2 : star v ⬝ᵥ (matRpow B (-(1 / 2)) * (B - A) * matRpow B (-(1 / 2))) *ᵥ v =
        star (matRpow B (-(1 / 2)) *ᵥ v) ⬝ᵥ (B - A) *ᵥ (matRpow B (-(1 / 2)) *ᵥ v) := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        star_mulVec_eq_vecMul_conjTranspose, hBh]
    rw [← h1, hdiff_mat, h2]
  rw [posSemidef_iff_dot]
  constructor
  · rintro ⟨_, hq⟩ v
    have hnn := (Complex.le_def.mp (hq (matRpow B (-(1 / 2)) *ᵥ v))).1
    simp only [Complex.zero_re] at hnn; linarith [hquad v]
  · intro hle
    have hH : (B - A).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, hB.isHermitian.eq, hA.isHermitian.eq]
    refine ⟨hH, fun w => ?_⟩
    let v := matRpow B (1 / 2) *ᵥ w
    have hBw : matRpow B (-(1 / 2)) *ᵥ v = w := by
      simp only [v, Matrix.mulVec_mulVec, ← matRpow_add hB, neg_add_cancel, matRpow_zero hB, Matrix.one_mulVec]
    have hre : 0 ≤ (star w ⬝ᵥ (B - A) *ᵥ w).re := by rw [← hBw, ← hquad v]; linarith [hle v]
    have him : (star w ⬝ᵥ (B - A) *ᵥ w).im = 0 := by
      have hstar : star (star w ⬝ᵥ (B - A) *ᵥ w) = star w ⬝ᵥ (B - A) *ᵥ w := by
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_sum, star_mul, star_star, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        have hji := congr_fun (congr_fun hH.eq i) j; simp only [Matrix.conjTranspose_apply] at hji
        rw [← hji]; ring
      have := congr_arg Complex.im hstar; simp only [Complex.star_def, Complex.conj_im] at this; linarith
    rw [Complex.le_def]; exact ⟨by simpa using hre, by simpa using him.symm⟩

private lemma loewner_iff_mulVec_norm_rev {α : Type} [Fintype α] [DecidableEq α]
    {A B : Matrix α α ℂ} (hA : A.PosDef) (hB : B.PosDef) :
    (B - A).PosSemidef ↔
      ∀ v : α → ℂ, vecNormSq ((matRpow B (-(1 / 2)) * matRpow A (1 / 2)) *ᵥ v) ≤ vecNormSq v := by
  rw [loewner_iff_mulVec_norm hA hB]
  let T := matRpow A (1 / 2) * matRpow B (-(1 / 2))
  have hTh : Tᴴ = matRpow B (-(1 / 2)) * matRpow A (1 / 2) := by
    rw [Matrix.conjTranspose_mul, (posDef_matRpow hA _).isHermitian.eq, (posDef_matRpow hB _).isHermitian.eq]
  rw [← hTh]
  have half : ∀ M : Matrix α α ℂ, (∀ v, vecNormSq (M *ᵥ v) ≤ vecNormSq v) →
      ∀ v, vecNormSq (Mᴴ *ᵥ v) ≤ vecNormSq v := fun M hM v => by
    by_cases hv : Mᴴ *ᵥ v = 0
    · simp [hv, vecNormSq]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
    · let u := Mᴴ *ᵥ v
      have hdot : (star u ⬝ᵥ u).re = (star v ⬝ᵥ (M *ᵥ u)).re := by
        congr 1
        rw [show star u = star v ᵥ* M from by
          simpa [u, Matrix.conjTranspose_conjTranspose] using star_mulVec_eq_vecMul_conjTranspose Mᴴ v,
          ← Matrix.dotProduct_mulVec]
      have hnn_v : 0 ≤ vecNormSq v := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hnn_Mu : 0 ≤ vecNormSq (M *ᵥ u) := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hcs : ((star v ⬝ᵥ (M *ᵥ u)).re) ^ 2 ≤ vecNormSq v * vecNormSq (M *ᵥ u) := by
        have h1 : |(star v ⬝ᵥ (M *ᵥ u)).re| ≤ ‖star v ⬝ᵥ (M *ᵥ u)‖ := Complex.abs_re_le_norm _
        have h2 : ‖star v ⬝ᵥ (M *ᵥ u)‖ ≤ Real.sqrt (vecNormSq v) * Real.sqrt (vecNormSq (M *ᵥ u)) := by
          calc ‖∑ i, star (v i) * (M *ᵥ u) i‖ ≤ ∑ i, ‖star (v i) * (M *ᵥ u) i‖ := norm_sum_le _ _
            _ = ∑ i, ‖v i‖ * ‖(M *ᵥ u) i‖ := Finset.sum_congr rfl fun i _ => by rw [norm_mul, norm_star]
            _ ≤ Real.sqrt (∑ i, ‖v i‖ ^ 2) * Real.sqrt (∑ i, ‖(M *ᵥ u) i‖ ^ 2) := by
                simpa [sq] using Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i => ‖v i‖) (fun i => ‖(M *ᵥ u) i‖)
        have hsq := mul_self_le_mul_self (abs_nonneg _) (h1.trans h2)
        rw [← sq, sq_abs, mul_mul_mul_comm, Real.mul_self_sqrt hnn_v, Real.mul_self_sqrt hnn_Mu] at hsq
        exact hsq
      have hu_pos : 0 < vecNormSq u := vecNormSq_pos_of_ne_zero hv
      rw [vecNormSq_eq_dot] at hdot; rw [← hdot] at hcs
      have hMu := hM u; change vecNormSq u ≤ vecNormSq v; nlinarith
  exact ⟨half T, fun h => by simpa [T, Matrix.conjTranspose_conjTranspose] using half Tᴴ h⟩

private lemma loewner_heinz {α : Type} [Fintype α] [DecidableEq α]
    {A B : Matrix α α ℂ} (hA : A.PosDef) (hB : B.PosDef)
    (hle : (B - A).PosSemidef) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    (matRpow B s - matRpow A s).PosSemidef := by
  let S : Set ℝ := {r | (matRpow B r - matRpow A r).PosSemidef}
  have h0 : (0 : ℝ) ∈ S := by simp [S, matRpow_zero hA, matRpow_zero hB, Matrix.PosSemidef.zero]
  have h1 : (1 : ℝ) ∈ S := by simpa [S, matRpow_one hA, matRpow_one hB] using hle
  have hmid : ∀ r t, r ∈ S → t ∈ S → (r + t) / 2 ∈ S := by
    intro r t hr ht
    have h1r := (loewner_iff_mulVec_norm (posDef_matRpow hA r) (posDef_matRpow hB r)).mp hr
    have h2t := (loewner_iff_mulVec_norm_rev (posDef_matRpow hA t) (posDef_matRpow hB t)).mp ht
    let m := (r + t) / 2
    let M : Matrix α α ℂ := matRpow B (-(m / 2)) * matRpow A m * matRpow B (-(m / 2))
    have hMh : M.IsHermitian := by
      rw [Matrix.IsHermitian]
      simp only [M, Matrix.conjTranspose_mul, (posDef_matRpow hB _).isHermitian.eq,
        (posDef_matRpow hA _).isHermitian.eq, Matrix.mul_assoc]
    have heig_le : ∀ i, hMh.eigenvalues i ≤ 1 := fun i => by
      let u : α → ℂ := (hMh.eigenvectorBasis i).ofLp
      have hu_ne : u ≠ 0 := fun hz => by
        have hn := hMh.eigenvectorBasis.orthonormal.1 i
        have : hMh.eigenvectorBasis i = 0 := by ext x; exact congr_fun hz x
        rw [this, norm_zero] at hn; exact zero_ne_one hn
      have hMu : M *ᵥ u = (hMh.eigenvalues i : ℂ) • u := by
        simpa [u, RCLike.ofReal_eq_complex_ofReal] using hMh.mulVec_eigenvectorBasis i
      let w : α → ℂ := matRpow B ((r - t) / 4) *ᵥ u
      have hw_ne : w ≠ 0 := fun hw => hu_ne <| by
        have := congr_arg (matRpow B (-((r - t) / 4)) *ᵥ ·) hw
        rw [Matrix.mulVec_mulVec, ← matRpow_add hB, neg_add_cancel, matRpow_zero hB,
          Matrix.one_mulVec, Matrix.mulVec_zero] at this; exact this
      have hprod : (matRpow B (-(t / 2)) * matRpow A (t / 2)) *
          (matRpow A (r / 2) * matRpow B (-(r / 2))) * matRpow B ((r - t) / 4) =
          matRpow B ((r - t) / 4) * M := by
        have hA_eq : matRpow A (t / 2) * matRpow A (r / 2) = matRpow A m := by rw [← matRpow_add hA]; congr 1; simp only [m]; ring
        have hB_l : matRpow B ((r - t) / 4) * matRpow B (-(m / 2)) = matRpow B (-(t / 2)) := by rw [← matRpow_add hB]; congr 1; simp only [m]; ring
        have hB_r : matRpow B (-(r / 2)) * matRpow B ((r - t) / 4) = matRpow B (-(m / 2)) := by rw [← matRpow_add hB]; congr 1; simp only [m]; ring
        calc _ = matRpow B (-(t / 2)) * (matRpow A (t / 2) * matRpow A (r / 2)) *
              (matRpow B (-(r / 2)) * matRpow B ((r - t) / 4)) := by simp only [Matrix.mul_assoc]
          _ = matRpow B (-(t / 2)) * matRpow A m * matRpow B (-(m / 2)) := by rw [hA_eq, hB_r]
          _ = matRpow B ((r - t) / 4) * M := by rw [← hB_l]; simp only [M, Matrix.mul_assoc]
      have hT_w : ((matRpow B (-(t / 2)) * matRpow A (t / 2)) *
          (matRpow A (r / 2) * matRpow B (-(r / 2)))) *ᵥ w = (hMh.eigenvalues i : ℂ) • w := by
        calc _ = (((matRpow B (-(t / 2)) * matRpow A (t / 2)) *
              (matRpow A (r / 2) * matRpow B (-(r / 2)))) * matRpow B ((r - t) / 4)) *ᵥ u := by rw [Matrix.mulVec_mulVec]
          _ = (matRpow B ((r - t) / 4) * M) *ᵥ u := by rw [hprod]
          _ = matRpow B ((r - t) / 4) *ᵥ (M *ᵥ u) := by rw [← Matrix.mulVec_mulVec]
          _ = (hMh.eigenvalues i : ℂ) • w := by rw [hMu, Matrix.mulVec_smul]
      have hnorm_le : vecNormSq ((hMh.eigenvalues i : ℂ) • w) ≤ vecNormSq w := by
        rw [← hT_w, ← Matrix.mulVec_mulVec]
        have hstep1 : vecNormSq ((matRpow B (-(t / 2)) * matRpow A (t / 2)) *ᵥ
            ((matRpow A (r / 2) * matRpow B (-(r / 2))) *ᵥ w)) ≤
            vecNormSq ((matRpow A (r / 2) * matRpow B (-(r / 2))) *ᵥ w) := by
          have hBt' : matRpow (matRpow B t) (-(1 / 2)) = matRpow B (-(t / 2)) := by rw [matRpow_rpow hB]; congr 1; ring
          have hAt' : matRpow (matRpow A t) (1 / 2) = matRpow A (t / 2) := by rw [matRpow_rpow hA]; congr 1; ring
          rw [← hBt', ← hAt']; exact h2t _
        have hstep2 : vecNormSq ((matRpow A (r / 2) * matRpow B (-(r / 2))) *ᵥ w) ≤ vecNormSq w := by
          have hBr' : matRpow (matRpow B r) (-(1 / 2)) = matRpow B (-(r / 2)) := by rw [matRpow_rpow hB]; congr 1; ring
          have hAr' : matRpow (matRpow A r) (1 / 2) = matRpow A (r / 2) := by rw [matRpow_rpow hA]; congr 1; ring
          rw [← hBr', ← hAr']; exact h1r w
        exact hstep1.trans hstep2
      have hscale : vecNormSq ((hMh.eigenvalues i : ℂ) • w) = (hMh.eigenvalues i) ^ 2 * vecNormSq w := by
        simp only [vecNormSq, Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
          Real.norm_eq_abs, mul_pow, sq_abs, ← Finset.mul_sum]
      rw [hscale] at hnorm_le
      have hsq_le : (hMh.eigenvalues i) ^ 2 ≤ 1 := by nlinarith [vecNormSq_pos_of_ne_zero hw_ne]
      nlinarith [sq_nonneg (hMh.eigenvalues i - 1)]
    have h1M : (1 - M).PosSemidef := by
      have hspec : 1 - M = (hMh.eigenvectorUnitary : Matrix α α ℂ) *
          Matrix.diagonal (fun i => ((1 - hMh.eigenvalues i : ℝ) : ℂ)) *
          (hMh.eigenvectorUnitary : Matrix α α ℂ)ᴴ := by
        have h1' : (1 : Matrix α α ℂ) = (hMh.eigenvectorUnitary : Matrix α α ℂ) *
            Matrix.diagonal (fun _ : α => (1 : ℂ)) * (hMh.eigenvectorUnitary : Matrix α α ℂ)ᴴ := by
          rw [Matrix.diagonal_one, Matrix.mul_one, unitary_mul_conjTranspose hMh.eigenvectorUnitary.2]
        conv_lhs => rw [h1']; arg 2; rw [herm_spectral hMh]
        rw [← Matrix.sub_mul, ← Matrix.mul_sub]; congr 2; ext i j; by_cases h : i = j <;> simp [h]
      rw [hspec]; refine Matrix.PosSemidef.mul_mul_conjTranspose_same ?_ _
      rw [Matrix.posSemidef_diagonal_iff]; intro i; exact_mod_cast sub_nonneg.mpr (heig_le i)
    have hBm := h1M.mul_mul_conjTranspose_same (matRpow B (m / 2))
    rw [(posDef_matRpow hB _).isHermitian.eq, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
      ← matRpow_add hB, show m / 2 + m / 2 = m by ring] at hBm
    have hcancel : matRpow B (m / 2) * M * matRpow B (m / 2) = matRpow A m := by
      simp only [M]
      calc _ = (matRpow B (m / 2) * matRpow B (-(m / 2))) * matRpow A m *
            (matRpow B (-(m / 2)) * matRpow B (m / 2)) := by simp only [Matrix.mul_assoc]
        _ = matRpow A m := by
            rw [matRpow_mul_neg hB, ← matRpow_add hB, neg_add_cancel, matRpow_zero hB, Matrix.one_mul, Matrix.mul_one]
    simpa [S, m, hcancel] using hBm
  have hdyadic : ∀ (n k : ℕ), k ≤ 2 ^ n → ((k : ℝ) / (2 ^ n : ℝ)) ∈ S := by
    intro n; induction n with
    | zero =>
      intro k hk; interval_cases k
      · simpa using h0
      · simpa using h1
    | succ n ih =>
      intro k hk
      by_cases heven : Even k
      · obtain ⟨j, rfl⟩ := heven
        have heq : ((j + j : ℕ) : ℝ) / (2 ^ (n + 1) : ℝ) = (j : ℝ) / (2 ^ n : ℝ) := by push_cast; rw [pow_succ]; ring
        rw [heq]; exact ih j (by omega)
      · obtain ⟨j, rfl⟩ := Nat.not_even_iff_odd.mp heven
        have heq : ((2 * j + 1 : ℕ) : ℝ) / (2 ^ (n + 1) : ℝ) =
            ((j : ℝ) / (2 ^ n : ℝ) + ((j + 1 : ℕ) : ℝ) / (2 ^ n : ℝ)) / 2 := by push_cast; rw [pow_succ]; ring
        rw [heq]; exact hmid _ _ (ih j (by omega)) (ih (j + 1) (by omega))
  have hcont_rpow : ∀ {X : Matrix α α ℂ} (hX : X.PosDef), ∀ i j, Continuous fun r : ℝ => matRpow X r i j :=
    fun {X} hX i j => by
    have hfun : (fun r : ℝ => matRpow X r i j) = fun r : ℝ =>
        ∑ k, (hX.isHermitian.eigenvectorUnitary : Matrix α α ℂ) i k *
          ((hX.isHermitian.eigenvalues k ^ r : ℝ) : ℂ) *
          star ((hX.isHermitian.eigenvectorUnitary : Matrix α α ℂ) j k) := by
      funext r; rw [matRpow_eq_conj_diag hX r]
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_eq_single k]; · simp
      · intro l _ hl; simp [hl]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    rw [hfun]
    exact continuous_finsetSum _ fun k _ => (continuous_const.mul (Complex.continuous_ofReal.comp
      (Real.continuous_const_rpow (hX.eigenvalues_pos k).ne'))).mul continuous_const
  rw [posSemidef_iff_dot]
  have hH_s : (matRpow B s - matRpow A s).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, (posDef_matRpow hB s).isHermitian.eq,
      (posDef_matRpow hA s).isHermitian.eq]
  refine ⟨hH_s, fun v => ?_⟩
  let seq : ℕ → ℝ := fun n => ((Nat.floor (s * (2 ^ n : ℝ)) : ℝ) / (2 ^ n : ℝ))
  have hseq_mem : ∀ n, seq n ∈ S := fun n => hdyadic n _ <|
    Nat.floor_le_of_le (by push_cast; nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) n])
  have hseq_lim : Tendsto seq atTop (𝓝 s) := by
    refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _) ?_
      (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2))))
    intro n; rw [Real.norm_eq_abs]
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have h1 := Nat.floor_le (mul_nonneg hs0 h2pos.le)
    have h2 := Nat.lt_floor_add_one (s * (2 ^ n : ℝ))
    have hsub1 : seq n - s ≤ 0 := by simp only [seq]; rw [sub_nonpos, div_le_iff₀ h2pos]; exact h1
    have hsub2 : -(1 / (2 : ℝ) ^ n) ≤ seq n - s := by
      have hd := div_le_div_of_nonneg_right (by linarith : s * (2 : ℝ) ^ n - 1 ≤ (Nat.floor (s * (2 : ℝ) ^ n) : ℝ)) h2pos.le
      have hdiv : (s * (2 : ℝ) ^ n - 1) / (2 : ℝ) ^ n = s - 1 / (2 : ℝ) ^ n := by field_simp [h2pos.ne']
      simp only [seq]; linarith
    rw [abs_of_nonpos hsub1]; simp only [Function.comp_def]
    linarith [show 1 / (2 : ℝ) ^ n = ((2 : ℝ) ^ n)⁻¹ from one_div _]
  have hquad_cont : Continuous fun r : ℝ => (star v ⬝ᵥ (matRpow B r - matRpow A r) *ᵥ v).re := by
    refine Complex.continuous_re.comp ?_
    simp only [dotProduct, Matrix.mulVec, Matrix.sub_apply]
    exact continuous_finsetSum _ fun i _ => continuous_const.mul <|
      continuous_finsetSum _ fun j _ => ((hcont_rpow hB i j).sub (hcont_rpow hA i j)).mul continuous_const
  have hre_nn : 0 ≤ (star v ⬝ᵥ (matRpow B s - matRpow A s) *ᵥ v).re :=
    ge_of_tendsto (hquad_cont.continuousAt.tendsto.comp hseq_lim) (Filter.Eventually.of_forall fun n =>
      (Complex.le_def.mp (((posSemidef_iff_dot _).mp (hseq_mem n)).2 v)).1)
  have him : (star v ⬝ᵥ (matRpow B s - matRpow A s) *ᵥ v).im = 0 := by
    have hstar : star (star v ⬝ᵥ (matRpow B s - matRpow A s) *ᵥ v) = star v ⬝ᵥ (matRpow B s - matRpow A s) *ᵥ v := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_sum, star_mul, star_star, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      have hji := congr_fun (congr_fun hH_s.eq i) j; simp only [Matrix.conjTranspose_apply] at hji
      rw [← hji]; ring
    have := congr_arg Complex.im hstar; simp only [Complex.star_def, Complex.conj_im] at this; linarith
  rw [Complex.le_def]; exact ⟨by simpa using hre_nn, by simpa using him.symm⟩

/-! ## Compound matrices, Cauchy–Binet, and Araki–Lieb–Thirring -/

private lemma orderEmbedding_eq_of_image_eq {k N : ℕ} {I J : Fin k ↪o Fin N}
    (himg : Finset.univ.image (I : Fin k → Fin N) = Finset.univ.image (J : Fin k → Fin N)) : I = J := by
  apply DFunLike.ext; intro a
  have hord : ∀ m : ℕ, (hm : m < k) → I ⟨m, hm⟩ = J ⟨m, hm⟩ := by
    intro m; induction m using Nat.strong_induction_on with
    | h m ih =>
      intro hm
      rcases Finset.mem_image.mp (himg ▸ Finset.mem_image_of_mem (I : Fin k → Fin N) (Finset.mem_univ (⟨m, hm⟩ : Fin k)))
        with ⟨b, _, hb⟩
      rcases Finset.mem_image.mp (himg.symm ▸ Finset.mem_image_of_mem (J : Fin k → Fin N) (Finset.mem_univ (⟨m, hm⟩ : Fin k)))
        with ⟨a', _, ha'⟩
      have hge1 : m ≤ b.1 := by
        by_contra hlt; push Not at hlt
        have hval : b.1 = m := congr_arg Fin.val (I.injective ((ih b.1 hlt b.2).trans hb)); omega
      have hge2 : m ≤ a'.1 := by
        by_contra hlt; push Not at hlt
        have hval : a'.1 = m := congr_arg Fin.val (J.injective ((ih a'.1 hlt a'.2).symm.trans ha')); omega
      exact le_antisymm
        (by rw [← ha']; exact I.monotone (show (⟨m, hm⟩ : Fin k) ≤ a' from hge2))
        (by rw [← hb]; exact J.monotone (show (⟨m, hm⟩ : Fin k) ≤ b from hge1))
  exact hord a.1 a.2

private def compound {N : ℕ} (k : ℕ) (A : Matrix (Fin N) (Fin N) ℂ) :
    Matrix (Fin k ↪o Fin N) (Fin k ↪o Fin N) ℂ :=
  fun I J => (A.submatrix I J).det

private lemma compound_conjTranspose {N : ℕ} (k : ℕ) (A : Matrix (Fin N) (Fin N) ℂ) :
    compound k Aᴴ = (compound k A)ᴴ := by
  ext I J; simp only [compound, Matrix.conjTranspose_apply]
  have hsub : Aᴴ.submatrix I J = (A.submatrix J I)ᴴ := by ext a b; simp [Matrix.conjTranspose_apply]
  rw [hsub, Matrix.det_conjTranspose]

private lemma exists_row_ne_of_ne_orderEmbedding {k N : ℕ} {I J : Fin k ↪o Fin N} (h : I ≠ J) :
    ∃ a : Fin k, ∀ b : Fin k, I a ≠ J b := by
  by_contra hall; push Not at hall
  have hsub_fin : Finset.univ.image (I : Fin k → Fin N) ⊆ Finset.univ.image (J : Fin k → Fin N) := by
    intro x hx; rcases Finset.mem_image.mp hx with ⟨a, _, rfl⟩
    obtain ⟨b, hb⟩ := hall a; exact Finset.mem_image.mpr ⟨b, Finset.mem_univ _, hb.symm⟩
  have hcard : (Finset.univ.image (I : Fin k → Fin N)).card = (Finset.univ.image (J : Fin k → Fin N)).card := by
    rw [Finset.card_image_of_injective _ I.injective, Finset.card_image_of_injective _ J.injective]
  exact h (orderEmbedding_eq_of_image_eq (Finset.eq_of_subset_of_card_le hsub_fin hcard.ge))

private lemma compound_one {N : ℕ} (k : ℕ) : compound (N := N) k 1 = 1 := by
  ext I J; simp only [compound, Matrix.one_apply]
  by_cases h : I = J
  · subst h
    have hsub : (1 : Matrix (Fin N) (Fin N) ℂ).submatrix I I = 1 := by
      ext a b; simp [Matrix.one_apply, I.injective.eq_iff]
    rw [hsub, Matrix.det_one, if_pos rfl]
  · rw [if_neg h]; obtain ⟨a0, ha0⟩ := exists_row_ne_of_ne_orderEmbedding h
    exact Matrix.det_eq_zero_of_row_eq_zero a0 fun b => by simp [ha0 b]

private lemma compound_diagonal {N : ℕ} (k : ℕ) (d : Fin N → ℂ) :
    compound k (Matrix.diagonal d) = Matrix.diagonal (fun I : Fin k ↪o Fin N => ∏ a : Fin k, d (I a)) := by
  ext I J; simp only [compound, Matrix.diagonal_apply]
  by_cases h : I = J
  · subst h
    have hsub : (Matrix.diagonal d).submatrix I I = Matrix.diagonal (fun a => d (I a)) := by
      ext a b; simp [Matrix.diagonal_apply, I.injective.eq_iff]
    rw [hsub, Matrix.det_diagonal, if_pos rfl]
  · rw [if_neg h]; obtain ⟨a0, ha0⟩ := exists_row_ne_of_ne_orderEmbedding h
    exact Matrix.det_eq_zero_of_row_eq_zero a0 fun b => by simp [ha0 b]

private lemma compound_mul {N : ℕ} (k : ℕ) (A B : Matrix (Fin N) (Fin N) ℂ) :
    compound k (A * B) = compound k A * compound k B := by
  ext I J; simp only [compound, Matrix.mul_apply]; rw [Matrix.det_apply]
  have hexp : ∀ σ : Equiv.Perm (Fin k),
      ∏ a : Fin k, ((A * B).submatrix I J) (σ a) a =
      ∑ f : Fin k → Fin N, ∏ a : Fin k, (A (I (σ a)) (f a) * B (f a) (J a)) := fun σ => by
    simp only [Matrix.submatrix_apply, Matrix.mul_apply]
    exact Fintype.prod_sum fun a r => A (I (σ a)) r * B r (J a)
  simp_rw [hexp, Finset.smul_sum]; rw [Finset.sum_comm]
  have hfactor : ∀ f : Fin k → Fin N,
      ∑ σ : Equiv.Perm (Fin k), (Equiv.Perm.sign σ : ℤˣ) • ∏ a : Fin k, (A (I (σ a)) (f a) * B (f a) (J a)) =
      (A.submatrix I f).det * ∏ a : Fin k, B (f a) (J a) := fun f => by
    rw [Matrix.det_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Finset.prod_mul_distrib, Units.smul_def, zsmul_eq_mul, Units.smul_def, zsmul_eq_mul]
    simp only [Matrix.submatrix_apply]; ring
  simp_rw [hfactor]
  have hnoninj : ∀ f : Fin k → Fin N, ¬ Function.Injective f →
      (A.submatrix I f).det * ∏ a : Fin k, B (f a) (J a) = 0 := fun f hf => by
    unfold Function.Injective at hf; push Not at hf; obtain ⟨a, b, hab, hne⟩ := hf
    rw [Matrix.det_zero_of_column_eq hne (fun r => by simp [hab]), zero_mul]
  rw [← Finset.sum_filter_of_ne (p := fun f : Fin k → Fin N => Function.Injective f)
    (fun f _ hne => by by_contra h; exact hne (hnoninj f h))]
  let φ : (Fin k ↪o Fin N) × Equiv.Perm (Fin k) → (Fin k → Fin N) := fun p => p.1 ∘ p.2
  have hφ_inj : Function.Injective φ := by
    rintro ⟨K1, τ1⟩ ⟨K2, τ2⟩ h
    have hK : K1 = K2 := orderEmbedding_eq_of_image_eq <| by
      ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨fun ⟨a, ha⟩ => ⟨τ2 (τ1.symm a), by simpa [φ, ha] using (congr_fun h (τ1.symm a)).symm⟩,
             fun ⟨a, ha⟩ => ⟨τ1 (τ2.symm a), by simpa [φ, ha] using congr_fun h (τ2.symm a)⟩⟩
    subst hK; exact Prod.ext rfl (Equiv.ext fun a => K1.injective (congr_fun h a))
  have hφ_surj : ∀ f ∈ Finset.univ.filter (fun f : Fin k → Fin N => Function.Injective f),
      ∃ p : (Fin k ↪o Fin N) × Equiv.Perm (Fin k), φ p = f := fun f hf => by
    have hinj := (Finset.mem_filter.mp hf).2
    let s : Finset (Fin N) := Finset.univ.image f
    have hcard : s.card = k := by rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
    let e_ord : Fin k ≃o s := s.orderIsoOfFin hcard
    let K : Fin k ↪o Fin N := e_ord.toOrderEmbedding.trans (OrderEmbedding.subtype _)
    let τ_fun : Fin k → Fin k := fun a => e_ord.symm ⟨f a, Finset.mem_image_of_mem f (Finset.mem_univ a)⟩
    have hτ_inj : Function.Injective τ_fun := fun a b hab => hinj <| by
      have := congr_arg e_ord hab; simpa [τ_fun] using this
    exact ⟨(K, Equiv.ofBijective τ_fun (Finite.injective_iff_bijective.mp hτ_inj)),
      funext fun a => by simp [φ, K, τ_fun]⟩
  have hbij : ∑ f ∈ Finset.univ.filter (fun f : Fin k → Fin N => Function.Injective f),
      (A.submatrix I f).det * ∏ a : Fin k, B (f a) (J a) =
      ∑ K : Fin k ↪o Fin N, ∑ τ : Equiv.Perm (Fin k),
        (A.submatrix I (K ∘ τ)).det * ∏ a : Fin k, B (K (τ a)) (J a) := by
    rw [← Fintype.sum_prod_type']; symm
    exact Finset.sum_bij (fun p _ => φ p) (fun p _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.1.injective.comp p.2.injective⟩)
      (fun _ _ _ _ h => hφ_inj h) (fun f hf => by obtain ⟨p, hp⟩ := hφ_surj f hf; exact ⟨p, Finset.mem_univ _, hp⟩)
      (fun _ _ => rfl)
  rw [hbij]; refine Finset.sum_congr rfl fun K _ => ?_
  have hperm : ∀ τ : Equiv.Perm (Fin k),
      (A.submatrix I (K ∘ τ)).det = (Equiv.Perm.sign τ : ℤˣ) • (A.submatrix I K).det := fun τ => by
    change ((A.submatrix I K).submatrix id τ).det = _
    rw [Matrix.det_permute', Units.smul_def, zsmul_eq_mul]
  simp_rw [hperm]; rw [Matrix.det_apply (B.submatrix K J), Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  simp only [Matrix.submatrix_apply, Units.smul_def, zsmul_eq_mul]; ring

private lemma compound_unitary {N : ℕ} (k : ℕ) {U : Matrix (Fin N) (Fin N) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin N) ℂ) :
    compound k U ∈ Matrix.unitaryGroup (Fin k ↪o Fin N) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, ← compound_conjTranspose,
    ← compound_mul, unitary_mul_conjTranspose hU, compound_one]

private lemma compound_posDef {N : ℕ} (k : ℕ) {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.PosDef) :
    (compound k A).PosDef := by
  let U : Matrix (Fin N) (Fin N) ℂ := hA.isHermitian.eigenvectorUnitary
  have hCU := compound_unitary k hA.isHermitian.eigenvectorUnitary.2
  have hC : compound k A = compound k U *
      Matrix.diagonal (fun I : Fin k ↪o Fin N => ((∏ a : Fin k, hA.isHermitian.eigenvalues (I a) : ℝ) : ℂ)) *
      (compound k U)ᴴ := by
    conv_lhs => rw [herm_spectral hA.isHermitian]
    rw [compound_mul, compound_mul, compound_conjTranspose, compound_diagonal]
    congr 2; congr 1; funext I; rw [Complex.ofReal_prod]
  rw [hC]
  have hd : (Matrix.diagonal fun I : Fin k ↪o Fin N => ((∏ a : Fin k, hA.isHermitian.eigenvalues (I a) : ℝ) : ℂ)).PosDef := by
    rw [Matrix.posDef_diagonal_iff]; intro I; exact_mod_cast Finset.prod_pos fun a _ => hA.eigenvalues_pos (I a)
  exact posDef_mul_mul_conjTranspose hd fun v hv => by
    have hCU1 : compound k U * (compound k U)ᴴ = 1 := unitary_mul_conjTranspose hCU
    have := congr_arg (compound k U *ᵥ ·) hv
    rw [Matrix.mulVec_mulVec, hCU1, Matrix.one_mulVec, Matrix.mulVec_zero] at this; exact this

private lemma compound_matRpow {N : ℕ} (k : ℕ) {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.PosDef) (r : ℝ) :
    compound k (matRpow A r) = matRpow (compound k A) r := by
  let U : Matrix (Fin N) (Fin N) ℂ := hA.isHermitian.eigenvectorUnitary
  have hCU := compound_unitary k hA.isHermitian.eigenvectorUnitary.2
  have hC_diag : ∀ s : ℝ, compound k (matRpow A s) = compound k U *
      Matrix.diagonal (fun I : Fin k ↪o Fin N => (((∏ a : Fin k, hA.isHermitian.eigenvalues (I a)) ^ s : ℝ) : ℂ)) *
      (compound k U)ᴴ := fun s => by
    rw [matRpow_eq_conj_diag hA s, compound_mul, compound_mul, compound_conjTranspose, compound_diagonal]
    congr 2; congr 1; funext I
    rw [← Complex.ofReal_prod, Real.finsetProd_rpow _ _ (fun a _ => (hA.eigenvalues_pos (I a)).le)]
  have hCA_spec : compound k A = compound k U *
      Matrix.diagonal (fun I : Fin k ↪o Fin N => ((∏ a : Fin k, hA.isHermitian.eigenvalues (I a) : ℝ) : ℂ)) *
      (compound k U)ᴴ := by
    have h1 := hC_diag 1; rw [matRpow_one hA] at h1; simpa using h1
  rw [hC_diag r, matRpow, hCA_spec, cfc_conj_diag _ hCU]
  congr 2; congr 1; funext I; simp [Finset.prod_pos fun a _ => hA.eigenvalues_pos (I a)]

private lemma araki_top_eig {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
    {A B : Matrix α α ℂ} (hA : A.PosDef) (hB : B.PosDef) {r : ℝ} (hr : 1 ≤ r) :
    let X := matRpow A (1 / 2) * B * matRpow A (1 / 2)
    let Y := matRpow A (r / 2) * matRpow B r * matRpow A (r / 2)
    ∀ (hX : X.PosDef) (hY : Y.PosDef) (i : α),
      (hX.isHermitian.eigenvalues i) ^ r ≤ Finset.univ.sup' Finset.univ_nonempty hY.isHermitian.eigenvalues := by
  intro X Y hX hY i
  let c : ℝ := Finset.univ.sup' Finset.univ_nonempty hY.isHermitian.eigenvalues
  have hc_pos : 0 < c := lt_of_lt_of_le (hY.eigenvalues_pos i) (Finset.le_sup' _ (Finset.mem_univ i))
  have hYc : ((c : ℂ) • 1 - Y).PosSemidef := by
    have hspec : (c : ℂ) • 1 - Y = (hY.isHermitian.eigenvectorUnitary : Matrix α α ℂ) *
        Matrix.diagonal (fun j => ((c - hY.isHermitian.eigenvalues j : ℝ) : ℂ)) *
        (hY.isHermitian.eigenvectorUnitary : Matrix α α ℂ)ᴴ := by
      have h1' : (c : ℂ) • (1 : Matrix α α ℂ) = (hY.isHermitian.eigenvectorUnitary : Matrix α α ℂ) *
          Matrix.diagonal (fun _ : α => (c : ℂ)) * (hY.isHermitian.eigenvectorUnitary : Matrix α α ℂ)ᴴ := by
        have hd : Matrix.diagonal (fun _ : α => (c : ℂ)) = (c : ℂ) • 1 := by ext a b; by_cases h : a = b <;> simp [h]
        rw [hd, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, unitary_mul_conjTranspose hY.isHermitian.eigenvectorUnitary.2]
      conv_lhs => rw [h1']; arg 2; rw [herm_spectral hY.isHermitian]
      rw [← Matrix.sub_mul, ← Matrix.mul_sub]; congr 2; ext a b; by_cases h : a = b <;> simp [h]
    rw [hspec]; refine Matrix.PosSemidef.mul_mul_conjTranspose_same ?_ _
    rw [Matrix.posSemidef_diagonal_iff]; intro j; exact_mod_cast sub_nonneg.mpr (Finset.le_sup' _ (Finset.mem_univ j))
  have hAr_le : ((c : ℂ) • matRpow A (-r) - matRpow B r).PosSemidef := by
    have h1 := hYc.mul_mul_conjTranspose_same (matRpow A (-(r / 2)))
    rw [(posDef_matRpow hA _).isHermitian.eq, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, ← matRpow_add hA, show -(r / 2) + -(r / 2) = -r by ring] at h1
    have hYcancel : matRpow A (-(r / 2)) * Y * matRpow A (-(r / 2)) = matRpow B r := by
      simp only [Y]
      calc _ = (matRpow A (-(r / 2)) * matRpow A (r / 2)) * matRpow B r *
            (matRpow A (r / 2) * matRpow A (-(r / 2))) := by simp only [Matrix.mul_assoc]
        _ = matRpow B r := by
            rw [← matRpow_add hA, neg_add_cancel, matRpow_zero hA, matRpow_mul_neg hA, Matrix.one_mul, Matrix.mul_one]
    rwa [hYcancel] at h1
  have hr_pos : 0 < r := by linarith
  have hLH := loewner_heinz (posDef_matRpow hB r) ((posDef_matRpow hA (-r)).smul (by exact_mod_cast hc_pos))
    hAr_le (inv_nonneg.mpr hr_pos.le) (inv_le_one_of_one_le₀ hr)
  rw [matRpow_rpow hB, mul_inv_cancel₀ hr_pos.ne', matRpow_one hB,
    matRpow_smul (posDef_matRpow hA (-r)) hc_pos r⁻¹, matRpow_rpow hA,
    show -r * r⁻¹ = -1 by field_simp [hr_pos.ne']] at hLH
  have hXle := hLH.mul_mul_conjTranspose_same (matRpow A (1 / 2))
  rw [(posDef_matRpow hA _).isHermitian.eq, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
    ← matRpow_add hA, ← matRpow_add hA, show (1 / 2 : ℝ) + -1 + 1 / 2 = 0 by ring, matRpow_zero hA] at hXle
  let v := (hX.isHermitian.eigenvectorBasis i).ofLp
  have hq := (Complex.le_def.mp (((posSemidef_iff_dot _).mp hXle).2 v)).1
  have hv_norm : vecNormSq v = 1 := by
    have hn := hX.isHermitian.eigenvectorBasis.orthonormal.1 i
    have hsq : ‖hX.isHermitian.eigenvectorBasis i‖ ^ 2 = 1 := by rw [hn, one_pow]
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at hsq; exact hsq
  have hXv : X *ᵥ v = (hX.isHermitian.eigenvalues i : ℂ) • v := by
    simpa [v, RCLike.ofReal_eq_complex_ofReal] using hX.isHermitian.mulVec_eigenvectorBasis i
  have hre_eval : (star v ⬝ᵥ (((c ^ r⁻¹ : ℝ) : ℂ) • (1 : Matrix α α ℂ) - X) *ᵥ v).re =
      c ^ r⁻¹ - hX.isHermitian.eigenvalues i := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hXv, dotProduct_sub,
      dotProduct_smul, dotProduct_smul, Complex.sub_re, smul_eq_mul, smul_eq_mul,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      vecNormSq_eq_dot, hv_norm, mul_one, mul_one]
  rw [hre_eval] at hq; simp only [Complex.zero_re] at hq
  have hpow := Real.rpow_le_rpow (hX.eigenvalues_pos i).le (by linarith : hX.isHermitian.eigenvalues i ≤ c ^ r⁻¹) hr_pos.le
  rwa [← Real.rpow_mul hc_pos.le, inv_mul_cancel₀ hr_pos.ne', Real.rpow_one] at hpow

private lemma weyl_log_majorization {N : ℕ} {x y : Fin N → ℝ}
    (hx_pos : ∀ i, 0 < x i) (hy_pos : ∀ i, 0 < y i) (hx_anti : Antitone x)
    (hmaj : ∀ k : Fin N, ∏ j : Fin N with j ≤ k, x j ≤ ∏ j : Fin N with j ≤ k, y j) :
    ∑ i : Fin N, x i ≤ ∑ i : Fin N, y i := by
  let u := fun i => Real.log (x i); let v := fun i => Real.log (y i)
  have hsum_maj : ∀ k : Fin N, ∑ j : Fin N with j ≤ k, u j ≤ ∑ j : Fin N with j ≤ k, v j := fun k => by
    have h1 := Real.log_le_log (Finset.prod_pos fun j _ => hx_pos j) (hmaj k)
    rwa [Real.log_prod (fun j _ => (hx_pos j).ne'), Real.log_prod (fun j _ => (hy_pos j).ne')] at h1
  let w : ℕ → ℝ := fun m => ∑ j : Fin N with j.1 < m, (v j - u j)
  have hw_nn : ∀ m : ℕ, m ≤ N → 0 ≤ w m := fun m hm => by
    cases m with
    | zero => simp [w]
    | succ m' =>
      have hfilt : (Finset.univ.filter fun j : Fin N => j.1 < m' + 1) =
          Finset.univ.filter fun j : Fin N => j ≤ ⟨m', by omega⟩ := by ext j; simp [Fin.le_iff_val_le_val]
      simp only [w, hfilt, Finset.sum_sub_distrib]; linarith [hsum_maj ⟨m', by omega⟩]
  have hdiff_w : ∀ i : Fin N, v i - u i = w (i.1 + 1) - w i.1 := fun i => by
    have hfilt : (Finset.univ.filter fun j : Fin N => j.1 < i.1 + 1) =
        insert i (Finset.univ.filter fun j : Fin N => j.1 < i.1) := by ext j; simp [Fin.ext_iff]; omega
    simp only [w, hfilt, Finset.sum_insert (by simp : i ∉ Finset.univ.filter (fun j : Fin N => j.1 < i.1))]; ring
  have hconv : ∀ i : Fin N, x i * (v i - u i) ≤ y i - x i := fun i => by
    have h1 := Real.add_one_le_exp (v i - u i)
    rw [Real.exp_sub, Real.exp_log (hy_pos i), Real.exp_log (hx_pos i)] at h1
    have hmul := mul_le_mul_of_nonneg_left h1 (hx_pos i).le
    rw [mul_add, mul_one, mul_div_cancel₀ _ (hx_pos i).ne'] at hmul; linarith
  have habel : 0 ≤ ∑ i : Fin N, x i * (w (i.1 + 1) - w i.1) := by
    cases N with
    | zero => simp
    | succ M =>
      have hsplit : ∑ i : Fin (M + 1), x i * (w (i.1 + 1) - w i.1) =
          x ⟨M, by omega⟩ * w (M + 1) + ∑ i : Fin M, (x i.castSucc - x i.succ) * w (i.1 + 1) := by
        simp_rw [mul_sub, Finset.sum_sub_distrib]
        have h1 : ∑ i : Fin (M + 1), x i * w (i.1 + 1) =
            (∑ i : Fin M, x i.castSucc * w (i.1 + 1)) + x ⟨M, by omega⟩ * w (M + 1) := by rw [Fin.sum_univ_castSucc]; rfl
        have h2 : ∑ i : Fin (M + 1), x i * w i.1 = x 0 * w 0 + ∑ i : Fin M, x i.succ * w (i.1 + 1) := by rw [Fin.sum_univ_succ]; rfl
        rw [h1, h2, show w 0 = 0 by simp [w], mul_zero, zero_add]; simp_rw [sub_mul, Finset.sum_sub_distrib]; ring
      rw [hsplit]
      exact add_nonneg (mul_nonneg (hx_pos _).le (hw_nn (M + 1) le_rfl))
        (Finset.sum_nonneg fun i _ => mul_nonneg (sub_nonneg.mpr (hx_anti (Fin.castSucc_le_succ i)))
          (hw_nn (i.1 + 1) (by omega)))
  have htot : ∑ i : Fin N, x i * (w (i.1 + 1) - w i.1) ≤ ∑ i : Fin N, (y i - x i) :=
    Finset.sum_le_sum fun i _ => by rw [← hdiff_w i]; exact hconv i
  rw [Finset.sum_sub_distrib] at htot; linarith

private lemma compound_eigenvalues_multiset {N m : ℕ} {M : Matrix (Fin N) (Fin N) ℂ} (hM : M.PosDef) :
    (Finset.univ.val.map fun K : Fin m ↪o Fin N => ((∏ a : Fin m, hM.isHermitian.eigenvalues (K a) : ℝ) : ℂ)) =
    (Finset.univ.val.map fun J : Fin m ↪o Fin N => ((compound_posDef m hM).isHermitian.eigenvalues J : ℂ)) := by
  let U : Matrix (Fin N) (Fin N) ℂ := hM.isHermitian.eigenvectorUnitary
  have hCU := compound_unitary m hM.isHermitian.eigenvectorUnitary.2
  have hspec : compound m M = compound m U *
      Matrix.diagonal (fun K : Fin m ↪o Fin N => ((∏ a : Fin m, hM.isHermitian.eigenvalues (K a) : ℝ) : ℂ)) *
      (compound m U)ᴴ := by
    conv_lhs => rw [herm_spectral hM.isHermitian]
    rw [compound_mul, compound_mul, compound_conjTranspose, compound_diagonal]
    congr 2; congr 1; funext K; rw [Complex.ofReal_prod]
  have hcp1 : (compound m M).charpoly =
      ∏ K : Fin m ↪o Fin N, (Polynomial.X - Polynomial.C ((∏ a : Fin m, hM.isHermitian.eigenvalues (K a) : ℝ) : ℂ)) := by
    rw [hspec, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, unitary_conjTranspose_mul hCU,
      Matrix.one_mul, Matrix.charpoly_diagonal]
  have hcp2 : (compound m M).charpoly =
      ∏ J : Fin m ↪o Fin N, (Polynomial.X - Polynomial.C (((compound_posDef m hM).isHermitian.eigenvalues J : ℝ) : ℂ)) := by
    have h := (compound_posDef m hM).isHermitian.charpoly_cfc_eq (id : ℝ → ℝ)
    have hid : cfc (id : ℝ → ℝ) (compound m M) = compound m M := by
      conv_lhs => rw [herm_spectral (compound_posDef m hM).isHermitian]
      rw [cfc_conj_diag _ (compound_posDef m hM).isHermitian.eigenvectorUnitary.2]
      exact (herm_spectral (compound_posDef m hM).isHermitian).symm
    rw [hid] at h; simpa [RCLike.ofReal_eq_complex_ofReal] using h
  have hprod_roots : ∀ f : (Fin m ↪o Fin N) → ℂ,
      (∏ K : Fin m ↪o Fin N, (Polynomial.X - Polynomial.C (f K))).roots = Finset.univ.val.map f := fun f => by
    rw [Polynomial.roots_prod _ _ (Finset.prod_ne_zero_iff.mpr fun K _ => Polynomial.X_sub_C_ne_zero (f K))]
    simp [Polynomial.roots_X_sub_C, Multiset.bind_singleton]
  have hr := congr_arg Polynomial.roots (hcp1.symm.trans hcp2)
  rwa [hprod_roots, hprod_roots] at hr

private lemma eigenvalues_congr {α : Type} [Fintype α] [DecidableEq α]
    {A B : Matrix α α ℂ} (h : A = B) (hA : A.IsHermitian) (hB : B.IsHermitian) :
    hA.eigenvalues = hB.eigenvalues := by
  subst h; rfl

private lemma araki_lieb_thirring {α : Type} [Fintype α] [DecidableEq α]
    {A B : Matrix α α ℂ} (hA : A.PosDef) (hB : B.PosDef) {r : ℝ} (hr : 1 ≤ r) :
    (Matrix.trace (matRpow (matRpow A (1 / 2) * B * matRpow A (1 / 2)) r)).re ≤
      (Matrix.trace (matRpow A r * matRpow B r)).re := by
  let N := Fintype.card α; let e : Fin N ≃ α := (Fintype.equivFin α).symm
  have hsub_mul : ∀ (M1 M2 : Matrix α α ℂ), (M1 * M2).submatrix e e = M1.submatrix e e * M2.submatrix e e := by
    intro M1 M2; ext i j; simp only [Matrix.submatrix_apply, Matrix.mul_apply]
    exact (Equiv.sum_comp e fun k => M1 (e i) k * M2 k (e j)).symm
  have hsub_tr : ∀ (M : Matrix α α ℂ), Matrix.trace (M.submatrix e e) = Matrix.trace M :=
    fun M => Equiv.sum_comp e fun k => M k k
  have hsub_pd : ∀ {M : Matrix α α ℂ}, M.PosDef → (M.submatrix e e).PosDef := fun {M} hM => by
    rw [posDef_iff_dot] at hM ⊢
    refine ⟨by ext i j; simpa [Matrix.conjTranspose_apply] using congr_fun (congr_fun hM.1 (e i)) (e j), fun v hv => ?_⟩
    have hv' : v ∘ e.symm ≠ 0 := fun h => hv (funext fun i => by simpa using congr_fun h (e i))
    have heq : star v ⬝ᵥ (M.submatrix e e) *ᵥ v = star (v ∘ e.symm) ⬝ᵥ M *ᵥ (v ∘ e.symm) := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Function.comp_apply]
      rw [← Equiv.sum_comp e]; refine Finset.sum_congr rfl fun i _ => ?_
      congr 1; · simp
      rw [← Equiv.sum_comp e]; exact Finset.sum_congr rfl fun j _ => by simp
    rw [heq]; exact hM.2 _ hv'
  have hsub_rpow : ∀ {M : Matrix α α ℂ} (hM : M.PosDef) (s : ℝ),
      (matRpow M s).submatrix e e = matRpow (M.submatrix e e) s := fun {M} hM s => by
    let U : Matrix (Fin N) (Fin N) ℂ := (hM.isHermitian.eigenvectorUnitary : Matrix α α ℂ).submatrix e e
    have hsub_ct : ((hM.isHermitian.eigenvectorUnitary : Matrix α α ℂ)ᴴ).submatrix e e = Uᴴ := by
      ext i j; simp [U, Matrix.conjTranspose_apply]
    have hU : U ∈ Matrix.unitaryGroup (Fin N) ℂ := by
      rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, ← hsub_ct, ← hsub_mul,
        unitary_mul_conjTranspose hM.isHermitian.eigenvectorUnitary.2]
      ext i j; simp [Matrix.one_apply, e.injective.eq_iff]
    have hdiag_sub : ∀ f : α → ℝ, (Matrix.diagonal fun i => (f i : ℂ)).submatrix e e =
        Matrix.diagonal fun i => (f (e i) : ℂ) := fun f => by
      ext i j; simp [Matrix.diagonal_apply, e.injective.eq_iff]
    have hM_spec : M.submatrix e e = U * Matrix.diagonal (fun i => (hM.isHermitian.eigenvalues (e i) : ℂ)) * Uᴴ := by
      conv_lhs => rw [herm_spectral hM.isHermitian]
      rw [hsub_mul, hsub_mul, hdiag_sub, hsub_ct]
    rw [matRpow_eq_conj_diag hM s, hsub_mul, hsub_mul, hdiag_sub, hsub_ct]
    unfold matRpow; rw [hM_spec, cfc_conj_diag U hU]
    congr 2; congr 1; funext i; simp [hM.eigenvalues_pos (e i)]
  let A' := A.submatrix e e; let B' := B.submatrix e e
  have hA' := hsub_pd hA; have hB' := hsub_pd hB
  let X' := matRpow A' (1 / 2) * B' * matRpow A' (1 / 2)
  let Y' := matRpow A' (r / 2) * matRpow B' r * matRpow A' (r / 2)
  have hX' : X'.PosDef := by
    have h1 := posDef_conj_posDef (posDef_matRpow hA' (1 / 2)) hB'
    rwa [(posDef_matRpow hA' (1 / 2)).isHermitian.eq] at h1
  have hY' : Y'.PosDef := by
    have h1 := posDef_conj_posDef (posDef_matRpow hA' (r / 2)) (posDef_matRpow hB' r)
    rwa [(posDef_matRpow hA' (r / 2)).isHermitian.eq] at h1
  have hLHS : (Matrix.trace (matRpow (matRpow A (1 / 2) * B * matRpow A (1 / 2)) r)).re =
      (Matrix.trace (matRpow X' r)).re := by
    rw [← hsub_tr, hsub_rpow (by
      have h1 := posDef_conj_posDef (posDef_matRpow hA (1 / 2)) hB
      rwa [(posDef_matRpow hA (1 / 2)).isHermitian.eq] at h1), hsub_mul, hsub_mul, hsub_rpow hA]
  have hRHS : (Matrix.trace (matRpow A r * matRpow B r)).re = (Matrix.trace Y').re := by
    rw [← hsub_tr, hsub_mul, hsub_rpow hA, hsub_rpow hB]
    have hcyc : Matrix.trace Y' = Matrix.trace (matRpow A' r * matRpow B' r) := by
      simp only [Y']; rw [Matrix.trace_mul_cycle, ← matRpow_add hA', show r / 2 + r / 2 = r by ring]
    rw [hcyc]
  rw [hLHS, hRHS]
  let px : Equiv.Perm (Fin N) := Tuple.sort fun j => OrderDual.toDual (hX'.isHermitian.eigenvalues j)
  let py : Equiv.Perm (Fin N) := Tuple.sort fun j => OrderDual.toDual (hY'.isHermitian.eigenvalues j)
  have hx_anti : Antitone (fun i : Fin N => (hX'.isHermitian.eigenvalues (px i)) ^ r) := fun i j hij => by
    have hle : hX'.isHermitian.eigenvalues (px j) ≤ hX'.isHermitian.eigenvalues (px i) :=
      Tuple.monotone_sort (fun l => OrderDual.toDual (hX'.isHermitian.eigenvalues l)) hij
    exact Real.rpow_le_rpow (hX'.eigenvalues_pos _).le hle (by linarith)
  have hy_anti : Antitone (fun i : Fin N => hY'.isHermitian.eigenvalues (py i)) := fun i j hij =>
    Tuple.monotone_sort (fun l => OrderDual.toDual (hY'.isHermitian.eigenvalues l)) hij
  have htrX : (Matrix.trace (matRpow X' r)).re = ∑ i : Fin N, (hX'.isHermitian.eigenvalues (px i)) ^ r := by
    rw [matRpow_eq_conj_diag hX' r, Matrix.trace_mul_cycle,
      unitary_conjTranspose_mul hX'.isHermitian.eigenvectorUnitary.2, Matrix.one_mul]
    simp only [Matrix.trace, Matrix.diag, Matrix.diagonal_apply, ↓reduceIte, Complex.re_sum, Complex.ofReal_re]
    exact (Equiv.sum_comp px fun j => hX'.isHermitian.eigenvalues j ^ r).symm
  have htrY : (Matrix.trace Y').re = ∑ i : Fin N, hY'.isHermitian.eigenvalues (py i) := by
    rw [hY'.isHermitian.trace_eq_sum_eigenvalues]; simp only [Complex.re_sum]
    exact (Equiv.sum_comp py hY'.isHermitian.eigenvalues).symm
  rw [htrX, htrY]
  refine weyl_log_majorization (fun i => Real.rpow_pos_of_pos (hX'.eigenvalues_pos _) r)
    (fun i => hY'.eigenvalues_pos _) hx_anti fun k => ?_
  let m := k.1 + 1
  have hC_X : compound m X' = matRpow (compound m A') (1 / 2) * compound m B' * matRpow (compound m A') (1 / 2) := by
    simp only [X', compound_mul]; rw [compound_matRpow m (A := A') hA']
  have hC_Y : compound m Y' = matRpow (compound m A') (r / 2) * matRpow (compound m B') r * matRpow (compound m A') (r / 2) := by
    simp only [Y', compound_mul]; rw [compound_matRpow m (A := A') hA', compound_matRpow m (A := B') hB']
  have hne_emb : Nonempty (Fin m ↪o Fin N) := ⟨Fin.castLEOrderEmb (by omega)⟩
  let sX : Finset (Fin N) := (Finset.univ.filter fun j : Fin N => j ≤ k).image px
  have hsX_card : sX.card = m := by
    rw [Finset.card_image_of_injective _ px.injective]
    have hfilt : (Finset.univ.filter fun j : Fin N => j ≤ k) =
        Finset.univ.image (fun a : Fin m => (⟨a.1, by omega⟩ : Fin N)) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Fin.le_iff_val_le_val]
      exact ⟨fun hj => ⟨⟨j.1, by omega⟩, by ext; rfl⟩, fun ⟨a, ha⟩ => by subst ha; exact Nat.le_of_lt_succ a.2⟩
    rw [hfilt, Finset.card_image_of_injective _ (fun a b h => Fin.ext (by simpa using h)), Finset.card_fin]
  let I0 : Fin m ↪o Fin N := (sX.orderIsoOfFin hsX_card).toOrderEmbedding.trans (OrderEmbedding.subtype _)
  have hprod_I0 : ∏ a : Fin m, hX'.isHermitian.eigenvalues (I0 a) =
      ∏ j : Fin N with j ≤ k, hX'.isHermitian.eigenvalues (px j) := by
    have h1 : ∏ a : Fin m, hX'.isHermitian.eigenvalues (I0 a) = ∏ x ∈ sX, hX'.isHermitian.eigenvalues x :=
      Finset.prod_bij (fun a _ => I0 a) (fun a _ => (sX.orderIsoOfFin hsX_card a).2)
        (fun a b _ _ h => I0.injective h)
        (fun x hx => ⟨(sX.orderIsoOfFin hsX_card).symm ⟨x, hx⟩, Finset.mem_univ _, by simp [I0]⟩)
        (fun _ _ => rfl)
    rw [h1, Finset.prod_image (fun a _ b _ h => px.injective h)]
  have hmemX : ((∏ a : Fin m, hX'.isHermitian.eigenvalues (I0 a) : ℝ) : ℂ) ∈
      Finset.univ.val.map (fun J : Fin m ↪o Fin N => ((compound_posDef m hX').isHermitian.eigenvalues J : ℂ)) := by
    rw [← compound_eigenvalues_multiset hX']; exact Multiset.mem_map_of_mem _ (Finset.mem_univ I0)
  rcases Multiset.mem_map.mp hmemX with ⟨J0, _, hJ0_c⟩
  have hJ0 : (compound_posDef m hX').isHermitian.eigenvalues J0 = ∏ a : Fin m, hX'.isHermitian.eigenvalues (I0 a) :=
    Complex.ofReal_injective hJ0_c
  have hCX_pd : (matRpow (compound m A') (1 / 2) * compound m B' * matRpow (compound m A') (1 / 2)).PosDef := by
    rw [← hC_X]; exact compound_posDef m hX'
  have hCY_pd : (matRpow (compound m A') (r / 2) * matRpow (compound m B') r * matRpow (compound m A') (r / 2)).PosDef := by
    rw [← hC_Y]; exact compound_posDef m hY'
  have haraki := @araki_top_eig _ _ _ hne_emb _ _ (compound_posDef m hA') (compound_posDef m hB') r hr hCX_pd hCY_pd J0
  have hJ0' : hCX_pd.isHermitian.eigenvalues J0 = (compound_posDef m hX').isHermitian.eigenvalues J0 :=
    congr_fun (eigenvalues_congr hC_X.symm hCX_pd.isHermitian (compound_posDef m hX').isHermitian) J0
  have hsup_le : Finset.univ.sup' (@Finset.univ_nonempty _ _ hne_emb) hCY_pd.isHermitian.eigenvalues ≤
      ∏ j : Fin N with j ≤ k, hY'.isHermitian.eigenvalues (py j) := by
    rw [Finset.sup'_le_iff]; intro J _
    have hJY : hCY_pd.isHermitian.eigenvalues J = (compound_posDef m hY').isHermitian.eigenvalues J :=
      congr_fun (eigenvalues_congr hC_Y.symm hCY_pd.isHermitian (compound_posDef m hY').isHermitian) J
    rw [hJY]
    have hmemY : (((compound_posDef m hY').isHermitian.eigenvalues J : ℝ) : ℂ) ∈
        Finset.univ.val.map (fun K : Fin m ↪o Fin N => ((∏ a : Fin m, hY'.isHermitian.eigenvalues (K a) : ℝ) : ℂ)) := by
      rw [compound_eigenvalues_multiset hY']; exact Multiset.mem_map_of_mem _ (Finset.mem_univ J)
    rcases Multiset.mem_map.mp hmemY with ⟨I, _, hI⟩
    rw [← Complex.ofReal_injective hI]
    let fI : Fin m → Fin N := fun a => py.symm (I a)
    have hfI_inj : Function.Injective fI := py.symm.injective.comp I.injective
    let s : Finset (Fin N) := Finset.univ.image fI
    have hs_card : s.card = m := by rw [Finset.card_image_of_injective _ hfI_inj, Finset.card_fin]
    let e_s : Fin m ≃o s := s.orderIsoOfFin hs_card
    have hprod_s : ∏ a : Fin m, hY'.isHermitian.eigenvalues (I a) = ∏ a : Fin m, hY'.isHermitian.eigenvalues (py (e_s a).1) := by
      have h1 : ∏ a : Fin m, hY'.isHermitian.eigenvalues (I a) = ∏ x ∈ s, hY'.isHermitian.eigenvalues (py x) := by
        rw [Finset.prod_image (fun a _ b _ h => hfI_inj h)]
        exact Finset.prod_congr rfl fun a _ => by simp [fI]
      rw [h1]; symm
      exact Finset.prod_bij (fun a _ => (e_s a).1) (fun a _ => (e_s a).2)
        (fun a b _ _ h => e_s.injective (Subtype.ext h))
        (fun x hx => ⟨e_s.symm ⟨x, hx⟩, Finset.mem_univ _, by simp⟩) (fun _ _ => rfl)
    have hprod_k : ∏ j : Fin N with j ≤ k, hY'.isHermitian.eigenvalues (py j) =
        ∏ a : Fin m, hY'.isHermitian.eigenvalues (py ⟨a.1, by omega⟩) := by
      symm
      exact Finset.prod_bij (fun a _ => (⟨a.1, by omega⟩ : Fin N))
        (fun a _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_of_lt_succ a.2⟩)
        (fun a b _ _ h => Fin.ext (by simpa using h))
        (fun j hj => ⟨⟨j.1, Nat.lt_succ_of_le (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, by ext; rfl⟩)
        (fun _ _ => rfl)
    rw [hprod_s, hprod_k]
    refine Finset.prod_le_prod (fun a _ => (hY'.eigenvalues_pos _).le) fun a _ => hy_anti ?_
    have hmono : ∀ n : ℕ, (hn : n < m) → n ≤ (e_s ⟨n, hn⟩).1.1 := by
      intro n; induction n with
      | zero => intro _; exact Nat.zero_le _
      | succ n ih =>
        intro hn
        have hlt : (e_s ⟨n, by omega⟩).1 < (e_s ⟨n + 1, hn⟩).1 :=
          e_s.strictMono (show (⟨n, by omega⟩ : Fin m) < ⟨n + 1, hn⟩ from Nat.lt_succ_self n)
        have := ih (by omega); omega
    exact hmono a.1 a.2
  have hpow_prod : (∏ j : Fin N with j ≤ k, hX'.isHermitian.eigenvalues (px j) ^ r) =
      (∏ j : Fin N with j ≤ k, hX'.isHermitian.eigenvalues (px j)) ^ r :=
    Real.finsetProd_rpow _ _ (fun j _ => (hX'.eigenvalues_pos (px j)).le) r
  rw [hpow_prod, ← hprod_I0, ← hJ0, ← hJ0']
  exact haraki.trans hsup_le

/-! ## Logarithmic Lieb–Thirring: positive-definite case and PSD extension -/

private lemma log_lieb_thirring_posDef {α : Type} [Fintype α] [DecidableEq α]
    {A B : Matrix α α ℂ} (hA : A.PosDef) (hB : B.PosDef) :
    let X := matRpow A (1 / 2) * B * matRpow A (1 / 2)
    ∀ (hX : X.PosDef),
      ∑ i, hX.isHermitian.eigenvalues i * Real.log (hX.isHermitian.eigenvalues i) ≤
        (Matrix.trace (A * matLog A * B)).re + (Matrix.trace (A * B * matLog B)).re := by
  intro X hX
  let F : ℝ → ℝ := fun r => (Matrix.trace (matRpow X r)).re
  let G : ℝ → ℝ := fun r => (Matrix.trace (matRpow A r * matRpow B r)).re
  let U : Matrix α α ℂ := hA.isHermitian.eigenvectorUnitary
  let V : Matrix α α ℂ := hB.isHermitian.eigenvectorUnitary
  let W : Matrix α α ℂ := Uᴴ * V
  have hF_eq : ∀ r, F r = ∑ i, hX.isHermitian.eigenvalues i ^ r := fun r => by
    simp only [F, matRpow_eq_conj_diag hX r, Matrix.trace_mul_cycle,
      unitary_conjTranspose_mul hX.isHermitian.eigenvectorUnitary.2, Matrix.one_mul]
    simp [Matrix.trace, Matrix.diag, Complex.re_sum]
  have hG_eq : ∀ r, G r = ∑ i, ∑ j, ‖W i j‖ ^ 2 *
      (hA.isHermitian.eigenvalues i ^ r * hB.isHermitian.eigenvalues j ^ r) := fun r => by
    simp only [G, matRpow_eq_conj_diag hA r, matRpow_eq_conj_diag hB r]
    exact trace_conj_diag_mul U V (fun i => hA.isHermitian.eigenvalues i ^ r) (fun j => hB.isHermitian.eigenvalues j ^ r)
  have htr_log : (Matrix.trace (A * matLog A * B)).re + (Matrix.trace (A * B * matLog B)).re =
      ∑ i, ∑ j, ‖W i j‖ ^ 2 *
        (hA.isHermitian.eigenvalues i * Real.log (hA.isHermitian.eigenvalues i) * hB.isHermitian.eigenvalues j +
         hA.isHermitian.eigenvalues i * (hB.isHermitian.eigenvalues j * Real.log (hB.isHermitian.eigenvalues j))) := by
    have hAlogA : A * matLog A = U * Matrix.diagonal (fun i =>
        ((hA.isHermitian.eigenvalues i * Real.log (hA.isHermitian.eigenvalues i) : ℝ) : ℂ)) * Uᴴ := by
      conv_lhs => arg 1; rw [herm_spectral hA.isHermitian]
      rw [matLog_eq_conj_diag hA]; simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Uᴴ U, unitary_conjTranspose_mul hA.isHermitian.eigenvectorUnitary.2,
        Matrix.one_mul, ← Matrix.mul_assoc (Matrix.diagonal _), Matrix.diagonal_mul_diagonal]
      congr 2; ext i j; by_cases h : i = j <;> simp [h]
    have hBlogB : B * matLog B = V * Matrix.diagonal (fun j =>
        ((hB.isHermitian.eigenvalues j * Real.log (hB.isHermitian.eigenvalues j) : ℝ) : ℂ)) * Vᴴ := by
      conv_lhs => arg 1; rw [herm_spectral hB.isHermitian]
      rw [matLog_eq_conj_diag hB]; simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Vᴴ V, unitary_conjTranspose_mul hB.isHermitian.eigenvectorUnitary.2,
        Matrix.one_mul, ← Matrix.mul_assoc (Matrix.diagonal _), Matrix.diagonal_mul_diagonal]
      congr 2; ext i j; by_cases h : i = j <;> simp [h]
    have h1 : (Matrix.trace (A * matLog A * B)).re =
        ∑ i, ∑ j, ‖W i j‖ ^ 2 * (hA.isHermitian.eigenvalues i * Real.log (hA.isHermitian.eigenvalues i) *
          hB.isHermitian.eigenvalues j) := by
      rw [hAlogA]; conv_lhs => arg 1; arg 1; arg 2; rw [herm_spectral hB.isHermitian]
      exact trace_conj_diag_mul U V _ _
    have h2 : (Matrix.trace (A * B * matLog B)).re =
        ∑ i, ∑ j, ‖W i j‖ ^ 2 * (hA.isHermitian.eigenvalues i *
          (hB.isHermitian.eigenvalues j * Real.log (hB.isHermitian.eigenvalues j))) := by
      rw [Matrix.mul_assoc, hBlogB]; conv_lhs => arg 1; arg 1; arg 1; rw [herm_spectral hA.isHermitian]
      exact trace_conj_diag_mul U V _ _
    rw [h1, h2]; simp_rw [mul_add, Finset.sum_add_distrib]
  have hderiv_rpow : ∀ {c : ℝ} (hc : 0 < c), HasDerivAt (fun r : ℝ => c ^ r) (c * Real.log c) 1 := fun {c} hc => by
    have hfun : (fun r : ℝ => c ^ r) = Real.exp ∘ (fun r => Real.log c * r) :=
      funext fun r => Real.rpow_def_of_pos hc r
    rw [hfun]
    have hd := (Real.hasDerivAt_exp (Real.log c * 1)).comp 1 ((hasDerivAt_id (1 : ℝ)).const_mul (Real.log c))
    simpa [mul_one, Real.exp_log hc] using hd
  have hF_deriv : HasDerivAt F (∑ i, hX.isHermitian.eigenvalues i * Real.log (hX.isHermitian.eigenvalues i)) 1 := by
    rw [show F = fun r => ∑ i, hX.isHermitian.eigenvalues i ^ r from funext hF_eq]
    exact HasDerivAt.fun_sum fun i _ => hderiv_rpow (hX.eigenvalues_pos i)
  have hG_deriv : HasDerivAt G ((Matrix.trace (A * matLog A * B)).re + (Matrix.trace (A * B * matLog B)).re) 1 := by
    rw [show G = fun r => ∑ i, ∑ j, ‖W i j‖ ^ 2 *
        (hA.isHermitian.eigenvalues i ^ r * hB.isHermitian.eigenvalues j ^ r) from funext hG_eq, htr_log]
    refine HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => ?_
    have hd := ((hderiv_rpow (hA.eigenvalues_pos i)).mul (hderiv_rpow (hB.eigenvalues_pos j))).const_mul (‖W i j‖ ^ 2)
    simpa [Real.rpow_one] using hd
  have hFG1 : F 1 = G 1 := by
    simp only [F, G, matRpow_one hX, matRpow_one hA, matRpow_one hB, X]
    rw [Matrix.trace_mul_cycle, ← matRpow_add hA, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, matRpow_one hA]
  have htend : Tendsto (fun r => (G r - F r) / (r - 1)) (𝓝[>] 1)
      (𝓝 ((Matrix.trace (A * matLog A * B)).re + (Matrix.trace (A * B * matLog B)).re -
        ∑ i, hX.isHermitian.eigenvalues i * Real.log (hX.isHermitian.eigenvalues i))) := by
    have hsub := (hG_deriv.sub hF_deriv).hasDerivWithinAt (s := Set.Ioi 1)
    rw [hasDerivWithinAt_iff_tendsto_slope, Set.sdiff_singleton_eq_self (by simp)] at hsub
    refine hsub.congr' (Filter.eventuallyEq_of_mem self_mem_nhdsWithin fun r _ => ?_)
    simp only [slope_def_field, Pi.sub_apply, hFG1, sub_self, sub_zero]
  have h0le := ge_of_tendsto htend (eventually_nhdsWithin_of_forall fun r (hr : 1 < r) =>
    div_nonneg (sub_nonneg.mpr (araki_lieb_thirring hA hB hr.le)) (sub_pos.mpr hr).le)
  linarith

private lemma tendsto_sum_eig_mul_log {α : Type} [Fintype α] [DecidableEq α]
    {f : ℝ → Matrix α α ℂ} {X : Matrix α α ℂ}
    (hf : ∀ i j, Tendsto (fun ε => f ε i j) (𝓝[>] 0) (𝓝 (X i j)))
    (hpsd : ∀ ε, (f ε).PosSemidef) (hX : X.PosSemidef) :
    Tendsto (fun ε => ∑ i, (hpsd ε).isHermitian.eigenvalues i * Real.log ((hpsd ε).isHermitian.eigenvalues i))
      (𝓝[>] 0) (𝓝 (∑ i, hX.isHermitian.eigenvalues i * Real.log (hX.isHermitian.eigenvalues i))) := by
  by_cases hne : Fintype.card α = 0
  · have : IsEmpty α := Fintype.card_eq_zero_iff.mp hne; simp
  · have hN_pos : (0 : ℝ) < Fintype.card α := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hne)
    let M : ℝ := (Matrix.trace X).re + 1
    have htr_lim : Tendsto (fun ε => (Matrix.trace (f ε)).re) (𝓝[>] 0) (𝓝 (Matrix.trace X).re) :=
      Complex.continuous_re.continuousAt.tendsto.comp (tendsto_finsetSum _ fun i _ => hf i i)
    have htr_ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), (Matrix.trace (f ε)).re ≤ M :=
      htr_lim.eventually (ge_mem_nhds (by linarith : (Matrix.trace X).re < M))
    have hpow_lim : ∀ k : ℕ, ∀ i j, Tendsto (fun ε => ((f ε) ^ k) i j) (𝓝[>] 0) (𝓝 ((X ^ k) i j)) := by
      intro k; induction k with
      | zero => intro i j; simp
      | succ k ih =>
        intro i j; simp_rw [pow_succ, Matrix.mul_apply]
        exact tendsto_finsetSum _ fun r _ => (ih i r).mul (hf r j)
    have htr_pow_herm : ∀ {Y : Matrix α α ℂ} (hH : Y.IsHermitian) (k : ℕ),
        Matrix.trace (Y ^ k) = ∑ i : α, (hH.eigenvalues i : ℂ) ^ k := fun {Y} hH k => by
      let U : Matrix α α ℂ := hH.eigenvectorUnitary
      have hUhU : Uᴴ * U = 1 := unitary_conjTranspose_mul hH.eigenvectorUnitary.2
      have hUUh : U * Uᴴ = 1 := unitary_mul_conjTranspose hH.eigenvectorUnitary.2
      have hpow : ∀ m : ℕ, Y ^ m = U * Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ) ^ m) * Uᴴ := by
        intro m; induction m with
        | zero =>
          simp only [pow_zero]; rw [show Matrix.diagonal (fun _ : α => (1 : ℂ)) = 1 from Matrix.diagonal_one,
            Matrix.mul_one, hUUh]
        | succ m ih =>
          rw [pow_succ, ih]; conv_lhs => arg 2; rw [herm_spectral hH]
          simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Uᴴ U, hUhU, Matrix.one_mul,
            ← Matrix.mul_assoc (Matrix.diagonal _), Matrix.diagonal_mul_diagonal]
          simp_rw [pow_succ]; rfl
      rw [hpow k, Matrix.trace_mul_cycle, hUhU, Matrix.one_mul]; simp [Matrix.trace, Matrix.diag]
    rw [Metric.tendsto_nhds]; intro η hη
    let δ : ℝ := η / (3 * Fintype.card α)
    have hcont_xlogx : ContinuousOn (fun x : ℝ => x * Real.log x) (Set.Icc 0 M) :=
      Real.continuous_negMulLog.neg.continuousOn.congr fun x _ => by simp [Real.negMulLog]
    obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn 0 M (fun x => x * Real.log x) hcont_xlogx δ (by positivity)
    let g : Matrix α α ℂ → ℝ := fun Y => (∑ k ∈ p.support, (p.coeff k : ℂ) * Matrix.trace (Y ^ k)).re
    have hg_eig : ∀ {Y : Matrix α α ℂ} (hH : Y.IsHermitian), g Y = ∑ i, p.eval (hH.eigenvalues i) := fun {Y} hH => by
      simp only [g]
      have htr_sum : ∑ k ∈ p.support, (p.coeff k : ℂ) * Matrix.trace (Y ^ k) =
          ∑ i, ((p.eval (hH.eigenvalues i) : ℝ) : ℂ) := by
        simp_rw [htr_pow_herm hH, Finset.mul_sum]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Polynomial.eval_eq_sum, Polynomial.sum_def]; push_cast; rfl
      rw [htr_sum]; simp [Complex.re_sum]
    have hg_lim : Tendsto (fun ε => g (f ε)) (𝓝[>] 0) (𝓝 (g X)) :=
      Complex.continuous_re.continuousAt.tendsto.comp <|
        tendsto_finsetSum _ fun k _ => tendsto_const_nhds.mul (tendsto_finsetSum _ fun i _ => hpow_lim k i i)
    have hg_ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), |g (f ε) - g X| < η / 3 := by
      filter_upwards [Metric.tendsto_nhds.mp hg_lim (η / 3) (by positivity)] with ε hε; rwa [Real.dist_eq] at hε
    have happrox : ∀ {Y : Matrix α α ℂ} (hY : Y.PosSemidef), (Matrix.trace Y).re ≤ M →
        |g Y - ∑ i, hY.isHermitian.eigenvalues i * Real.log (hY.isHermitian.eigenvalues i)| < η / 3 := fun {Y} hY htrY => by
      rw [hg_eig hY.isHermitian, ← Finset.sum_sub_distrib]
      have hsumY : ∑ i, hY.isHermitian.eigenvalues i = (Matrix.trace Y).re := by
        rw [hY.isHermitian.trace_eq_sum_eigenvalues]; simp [Complex.re_sum]
      calc |∑ i, (p.eval (hY.isHermitian.eigenvalues i) - hY.isHermitian.eigenvalues i * Real.log (hY.isHermitian.eigenvalues i))|
          ≤ ∑ i, |p.eval (hY.isHermitian.eigenvalues i) - hY.isHermitian.eigenvalues i * Real.log (hY.isHermitian.eigenvalues i)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ < ∑ _i : α, δ := Finset.sum_lt_sum_of_nonempty
            (Finset.univ_nonempty_iff.mpr (Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero hne)))
            fun i _ => hp _ ⟨hY.eigenvalues_nonneg i, by
              have hle := Finset.single_le_sum (fun j _ => hY.eigenvalues_nonneg j) (Finset.mem_univ i); linarith⟩
        _ = η / 3 := by simp [δ]; field_simp [hN_pos.ne']
    have hX_approx := happrox hX (by linarith)
    filter_upwards [htr_ev, hg_ev] with ε htrε hgε
    rw [Real.dist_eq]
    have hε_approx := happrox (hpsd ε) htrε
    have htri : ∀ a b c d : ℝ, |a - b| ≤ |c - a| + |c - d| + |d - b| := fun a b c d => by
      have : a - b = -(c - a) + (c - d) + (d - b) := by ring
      rw [this]
      calc |-(c - a) + (c - d) + (d - b)| ≤ |-(c - a) + (c - d)| + |d - b| := abs_add_le _ _
        _ ≤ |-(c - a)| + |c - d| + |d - b| := by linarith [abs_add_le (-(c - a)) (c - d)]
        _ = |c - a| + |c - d| + |d - b| := by rw [abs_neg]
    linarith [htri (∑ i, (hpsd ε).isHermitian.eigenvalues i * Real.log ((hpsd ε).isHermitian.eigenvalues i))
      (∑ i, hX.isHermitian.eigenvalues i * Real.log (hX.isHermitian.eigenvalues i)) (g (f ε)) (g X)]

theorem solution {α : Type} [Fintype α] [DecidableEq α]
    {A B : Matrix α α ℂ} (hA : A.PosSemidef) (hB : B.PosDef)
    (hX : (cfc Real.sqrt A * B * cfc Real.sqrt A).PosSemidef) :
    ∑ i, hX.isHermitian.eigenvalues i * Real.log (hX.isHermitian.eigenvalues i) ≤
      (Matrix.trace (cfc (fun x : ℝ => x * Real.log x) A * B)).re +
      (Matrix.trace (A * B * cfc Real.log B)).re := by
  let S : Matrix α α ℂ := cfc Real.sqrt A
  let X : Matrix α α ℂ := S * B * S
  let U : Matrix α α ℂ := hA.isHermitian.eigenvectorUnitary
  have hUhU : Uᴴ * U = 1 := unitary_conjTranspose_mul hA.isHermitian.eigenvectorUnitary.2
  have hUUh : U * Uᴴ = 1 := unitary_mul_conjTranspose hA.isHermitian.eigenvectorUnitary.2
  let Aε : ℝ → Matrix α α ℂ := fun ε => A + (ε : ℂ) • 1
  have hAε_spec : ∀ ε : ℝ, Aε ε = U * Matrix.diagonal (fun i => ((hA.isHermitian.eigenvalues i + ε : ℝ) : ℂ)) * Uᴴ := fun ε => by
    simp only [Aε]; conv_lhs => rw [herm_spectral hA.isHermitian]
    have h1 : (ε : ℂ) • (1 : Matrix α α ℂ) = U * Matrix.diagonal (fun _ : α => (ε : ℂ)) * Uᴴ := by
      have hd : Matrix.diagonal (fun _ : α => (ε : ℂ)) = (ε : ℂ) • 1 := by ext i j; by_cases h : i = j <;> simp [h]
      rw [hd, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUUh]
    rw [h1, ← Matrix.add_mul, ← Matrix.mul_add]; congr 2; ext i j; by_cases h : i = j <;> simp [h]
  have hAε_pd : ∀ ε > 0, (Aε ε).PosDef := fun ε hε =>
    posSemidef_add_posDef hA ((Matrix.PosDef.one (n := α) (R := ℂ)).smul (by exact_mod_cast hε))
  have hconj_entry : ∀ (d : α → ℝ) (i j : α),
      (U * Matrix.diagonal (fun k => (d k : ℂ)) * Uᴴ) i j = ∑ k, U i k * (d k : ℂ) * star (U j k) := fun d i j => by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_eq_single k]; · simp
    · intro l _ hl; simp [hl]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  let Xε : ℝ → Matrix α α ℂ := fun ε => matRpow (Aε ε) (1 / 2) * B * matRpow (Aε ε) (1 / 2)
  have hSε_eq : ∀ ε > 0, matRpow (Aε ε) (1 / 2) =
      U * Matrix.diagonal (fun i => (Real.sqrt (hA.isHermitian.eigenvalues i + ε) : ℂ)) * Uᴴ := fun ε hε => by
    unfold matRpow; rw [hAε_spec ε, cfc_conj_diag U hA.isHermitian.eigenvectorUnitary.2]
    congr 2; congr 1; funext i
    have hpos : 0 < hA.isHermitian.eigenvalues i + ε := add_pos_of_nonneg_of_pos (hA.eigenvalues_nonneg i) hε
    simp [hpos, Real.sqrt_eq_rpow]
  have hS_spec : S = U * Matrix.diagonal (fun k => (Real.sqrt (hA.isHermitian.eigenvalues k) : ℂ)) * Uᴴ := by
    simp only [S]; conv_lhs => rw [herm_spectral hA.isHermitian]
    exact cfc_conj_diag U hA.isHermitian.eigenvectorUnitary.2 _ _
  have hSε_lim : ∀ i j, Tendsto (fun ε => matRpow (Aε ε) (1 / 2) i j) (𝓝[>] 0) (𝓝 (S i j)) := fun i j => by
    rw [hS_spec, hconj_entry]
    have ht : Tendsto (fun ε : ℝ => ∑ k, U i k * (Real.sqrt (hA.isHermitian.eigenvalues k + ε) : ℂ) * star (U j k))
        (𝓝[>] 0) (𝓝 (∑ k, U i k * (Real.sqrt (hA.isHermitian.eigenvalues k) : ℂ) * star (U j k))) := by
      refine tendsto_finsetSum _ fun k _ => (tendsto_const_nhds.mul ?_).mul tendsto_const_nhds
      have hcont : Continuous fun ε : ℝ => (Real.sqrt (hA.isHermitian.eigenvalues k + ε) : ℂ) :=
        Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp (continuous_const.add continuous_id))
      simpa using tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi (0 : ℝ)) (hcont.continuousAt (x := (0 : ℝ)))
    exact ht.congr' (Filter.eventuallyEq_of_mem self_mem_nhdsWithin fun ε (hε : 0 < ε) => by
      rw [hSε_eq ε hε, hconj_entry])
  have hXε_lim : ∀ i j, Tendsto (fun ε => Xε ε i j) (𝓝[>] 0) (𝓝 (X i j)) := fun i j => by
    simp only [Xε, X, Matrix.mul_apply]
    exact tendsto_finsetSum _ fun l _ => (tendsto_finsetSum _ fun k _ => (hSε_lim i k).mul tendsto_const_nhds).mul (hSε_lim l j)
  have hXε_pd : ∀ ε > 0, (Xε ε).PosDef := fun ε hε => by
    have h1 := posDef_conj_posDef (posDef_matRpow (hAε_pd ε hε) (1 / 2)) hB
    rwa [(posDef_matRpow (hAε_pd ε hε) (1 / 2)).isHermitian.eq] at h1
  let Xε' : ℝ → Matrix α α ℂ := fun ε => if 0 < ε then Xε ε else X
  have hXε'_psd : ∀ ε, (Xε' ε).PosSemidef := fun ε => by
    by_cases hε : 0 < ε
    · simp only [Xε', hε, ↓reduceIte]; exact (hXε_pd ε hε).posSemidef
    · simp only [Xε', hε, ↓reduceIte]; exact hX
  have hXε'_lim : ∀ i j, Tendsto (fun ε => Xε' ε i j) (𝓝[>] 0) (𝓝 (X i j)) := fun i j =>
    (hXε_lim i j).congr' (Filter.eventuallyEq_of_mem self_mem_nhdsWithin fun ε (hε : 0 < ε) => by simp [Xε', hε])
  have hLHS_lim := tendsto_sum_eig_mul_log hXε'_lim hXε'_psd hX
  have hAlogA_lim : Tendsto (fun ε => (Matrix.trace (Aε ε * matLog (Aε ε) * B)).re) (𝓝[>] 0)
      (𝓝 (Matrix.trace (cfc (fun x : ℝ => x * Real.log x) A * B)).re) := by
    have hcfA : cfc (fun x : ℝ => x * Real.log x) A =
        U * Matrix.diagonal (fun k => ((hA.isHermitian.eigenvalues k * Real.log (hA.isHermitian.eigenvalues k) : ℝ) : ℂ)) * Uᴴ := by
      conv_lhs => rw [herm_spectral hA.isHermitian]
      exact cfc_conj_diag U hA.isHermitian.eigenvectorUnitary.2 _ _
    have hAε_mul : ∀ ε > 0, Aε ε * matLog (Aε ε) = U * Matrix.diagonal (fun k =>
        (((hA.isHermitian.eigenvalues k + ε) * Real.log (hA.isHermitian.eigenvalues k + ε) : ℝ) : ℂ)) * Uᴴ := fun ε _ => by
      unfold matLog; rw [hAε_spec ε, cfc_conj_diag U hA.isHermitian.eigenvectorUnitary.2]
      simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Uᴴ U, hUhU, Matrix.one_mul,
        ← Matrix.mul_assoc (Matrix.diagonal _), Matrix.diagonal_mul_diagonal]
      congr 2; ext i j; by_cases h : i = j <;> simp [h]
    have hentry : ∀ i j, Tendsto (fun ε => (Aε ε * matLog (Aε ε)) i j) (𝓝[>] 0)
        (𝓝 (cfc (fun x : ℝ => x * Real.log x) A i j)) := fun i j => by
      rw [hcfA, hconj_entry]
      have ht : Tendsto (fun ε : ℝ => ∑ k, U i k * (((hA.isHermitian.eigenvalues k + ε) *
            Real.log (hA.isHermitian.eigenvalues k + ε) : ℝ) : ℂ) * star (U j k))
          (𝓝[>] 0) (𝓝 (∑ k, U i k * ((hA.isHermitian.eigenvalues k * Real.log (hA.isHermitian.eigenvalues k) : ℝ) : ℂ) * star (U j k))) := by
        refine tendsto_finsetSum _ fun k _ => (tendsto_const_nhds.mul ?_).mul tendsto_const_nhds
        have hcont : Continuous fun ε : ℝ =>
            (((hA.isHermitian.eigenvalues k + ε) * Real.log (hA.isHermitian.eigenvalues k + ε) : ℝ) : ℂ) := by
          refine Complex.continuous_ofReal.comp ?_
          have : (fun ε : ℝ => (hA.isHermitian.eigenvalues k + ε) * Real.log (hA.isHermitian.eigenvalues k + ε)) =
              fun ε => -(Real.negMulLog (hA.isHermitian.eigenvalues k + ε)) := funext fun ε => by
            simp only [Real.negMulLog]; ring
          rw [this]; exact (Real.continuous_negMulLog.comp (continuous_const.add continuous_id)).neg
        simpa using tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi (0 : ℝ)) (hcont.continuousAt (x := (0 : ℝ)))
      exact ht.congr' (Filter.eventuallyEq_of_mem self_mem_nhdsWithin fun ε (hε : 0 < ε) => by
        rw [hAε_mul ε hε, hconj_entry])
    refine Complex.continuous_re.continuousAt.tendsto.comp ?_
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    exact tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => (hentry i j).mul tendsto_const_nhds
  have hABlogB_lim : Tendsto (fun ε => (Matrix.trace (Aε ε * B * matLog B)).re) (𝓝[>] 0)
      (𝓝 (Matrix.trace (A * B * cfc Real.log B)).re) := by
    have hcont : Continuous fun ε : ℝ => (Matrix.trace (Aε ε * B * matLog B)).re := by
      refine Complex.continuous_re.comp ?_
      simp only [Aε, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
        (continuous_finsetSum _ fun k _ => ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).mul continuous_const)).mul continuous_const
    simpa [Aε, matLog] using tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi (0 : ℝ)) (hcont.continuousAt (x := (0 : ℝ)))
  refine le_of_tendsto_of_tendsto hLHS_lim (hAlogA_lim.add hABlogB_lim)
    (Filter.eventually_of_mem self_mem_nhdsWithin fun ε (hε : 0 < ε) => ?_)
  dsimp only
  have heq : (hXε'_psd ε).isHermitian.eigenvalues = (hXε_pd ε hε).isHermitian.eigenvalues :=
    eigenvalues_congr (by simp [Xε', hε]) _ _
  rw [heq]; exact log_lieb_thirring_posDef (hAε_pd ε hε) hB (hXε_pd ε hε)
