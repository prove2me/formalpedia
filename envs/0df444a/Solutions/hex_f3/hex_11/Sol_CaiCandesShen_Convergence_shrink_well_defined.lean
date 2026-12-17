-- Prove2me | solution 1 for CaiCandesShen.Convergence.shrink_well_defined
-- status  : ACCEPTED   (prove)
-- author  : @soRaX-dot-curiou5
-- created : 2026-12-07T10:21:02.240664+00:00
-- url     : https://prove2.me/submissions/842abe38-f378-4670-8287-620012fd4a5f

import Mathlib
import Definitions.hex_03.hex_ce.Def_CaiCandesShen_Convergence_Iterations
open Filter Topology

namespace CaiCandesShen.Convergence

open Matrix

section aux

variable {n₁ n₂ : ℕ}

lemma aux_svt_fi_comm (A B : Mat n₁ n₂) : frobInner A B = frobInner B A := by
  unfold frobInner; simp [mul_comm]

lemma aux_svt_fi_add_left (A B C : Mat n₁ n₂) :
    frobInner (A + B) C = frobInner A C + frobInner B C := by
  unfold frobInner; simp [add_mul, Finset.sum_add_distrib]

lemma aux_svt_fi_sub_left (A B C : Mat n₁ n₂) :
    frobInner (A - B) C = frobInner A C - frobInner B C := by
  unfold frobInner; simp [sub_mul, Finset.sum_sub_distrib]

lemma aux_svt_fi_smul_left (c : ℝ) (A B : Mat n₁ n₂) :
    frobInner (c • A) B = c * frobInner A B := by
  unfold frobInner; simp [Finset.mul_sum, mul_assoc]

lemma aux_svt_fi_add_right (A B C : Mat n₁ n₂) :
    frobInner A (B + C) = frobInner A B + frobInner A C := by
  rw [aux_svt_fi_comm, aux_svt_fi_add_left, aux_svt_fi_comm B, aux_svt_fi_comm C]

lemma aux_svt_fi_sub_right (A B C : Mat n₁ n₂) :
    frobInner A (B - C) = frobInner A B - frobInner A C := by
  rw [aux_svt_fi_comm, aux_svt_fi_sub_left, aux_svt_fi_comm B, aux_svt_fi_comm C]

lemma aux_svt_fi_smul_right (c : ℝ) (A B : Mat n₁ n₂) :
    frobInner A (c • B) = c * frobInner A B := by
  rw [aux_svt_fi_comm, aux_svt_fi_smul_left, aux_svt_fi_comm]

lemma aux_svt_fi_zero_right (A : Mat n₁ n₂) : frobInner A 0 = 0 := by
  unfold frobInner; simp

lemma aux_svt_fi_self_nonneg (A : Mat n₁ n₂) : 0 ≤ frobInner A A :=
  Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => mul_self_nonneg _))

lemma aux_svt_frobNorm_sq (A : Mat n₁ n₂) : frobNorm A ^ 2 = frobInner A A :=
  Real.sq_sqrt (aux_svt_fi_self_nonneg A)

lemma aux_svt_fi_trace (A B : Mat n₁ n₂) : frobInner A B = trace (Aᵀ * B) := by
  unfold frobInner
  simp only [trace, diag, mul_apply, transpose_apply]
  rw [Finset.sum_comm]

lemma aux_svt_entry_sq_le (A : Mat n₁ n₂) (i : Fin n₁) (j : Fin n₂) :
    A i j * A i j ≤ frobInner A A := by
  unfold frobInner
  calc A i j * A i j ≤ ∑ j', A i j' * A i j' :=
        Finset.single_le_sum (f := fun j' => A i j' * A i j') (fun _ _ => mul_self_nonneg _)
          (Finset.mem_univ j)
    _ ≤ ∑ i', ∑ j', A i' j' * A i' j' :=
        Finset.single_le_sum (f := fun i' => ∑ j', A i' j' * A i' j')
          (fun _ _ => Finset.sum_nonneg (fun _ _ => mul_self_nonneg _)) (Finset.mem_univ i)

lemma aux_svt_fi_self_eq_zero {A : Mat n₁ n₂} (h : frobInner A A = 0) : A = 0 := by
  ext i j
  have h1 := aux_svt_entry_sq_le A i j
  have : A i j * A i j = 0 := le_antisymm (h ▸ h1) (mul_self_nonneg _)
  simpa using this

/-- operator-norm bound `‖G v‖ ≤ c ‖v‖`. -/
def aux_svt_opLe (c : ℝ) (G : Mat n₁ n₂) : Prop :=
  ∀ v : Fin n₂ → ℝ, (G *ᵥ v) ⬝ᵥ (G *ᵥ v) ≤ c ^ 2 * (v ⬝ᵥ v)

lemma aux_svt_dot_mulVec {m : ℕ} (A : Matrix (Fin n₁) (Fin m) ℝ) (x y : Fin m → ℝ) :
    (A *ᵥ x) ⬝ᵥ (A *ᵥ y) = ((Aᵀ * A) *ᵥ x) ⬝ᵥ y := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_mulVec, Matrix.mulVec_transpose]

lemma aux_svt_iso {m : ℕ} {U : Matrix (Fin n₁) (Fin m) ℝ} (hU : Uᵀ * U = 1) (x y : Fin m → ℝ) :
    (U *ᵥ x) ⬝ᵥ (U *ᵥ y) = x ⬝ᵥ y := by
  rw [aux_svt_dot_mulVec, hU, Matrix.one_mulVec]

lemma aux_svt_dot_sub_self {m : ℕ} (u w : Fin m → ℝ) :
    (u - w) ⬝ᵥ (u - w) = u ⬝ᵥ u - 2 * (u ⬝ᵥ w) + w ⬝ᵥ w := by
  simp only [sub_dotProduct, dotProduct_sub, dotProduct_comm w u]; ring

lemma aux_svt_dot_self_nonneg {m : ℕ} (u : Fin m → ℝ) : 0 ≤ u ⬝ᵥ u :=
  Finset.sum_nonneg (fun _ _ => mul_self_nonneg _)

lemma aux_svt_L3 {r : ℕ} {U : Matrix (Fin n₁) (Fin r) ℝ} {V : Matrix (Fin n₂) (Fin r) ℝ}
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) {c : ℝ} {g : Fin r → ℝ}
    (hg : ∀ i, 0 ≤ g i ∧ g i ≤ c) : aux_svt_opLe c (U * diagonal g * Vᵀ) := by
  intro v
  set w := Vᵀ *ᵥ v with hw
  have e1 : (U * diagonal g * Vᵀ) *ᵥ v = U *ᵥ (diagonal g *ᵥ w) := by
    simp [hw, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  rw [e1, aux_svt_iso hU]
  have e2 : (diagonal g *ᵥ w) ⬝ᵥ (diagonal g *ᵥ w) ≤ c ^ 2 * (w ⬝ᵥ w) := by
    simp only [Matrix.mulVec_diagonal, dotProduct, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    obtain ⟨h0, h1⟩ := hg i
    have : g i * g i ≤ c ^ 2 := by nlinarith
    nlinarith [mul_self_nonneg (w i)]
  have e3 : w ⬝ᵥ w ≤ v ⬝ᵥ v := by
    have h0 := aux_svt_dot_self_nonneg (v - V *ᵥ w)
    rw [aux_svt_dot_sub_self, aux_svt_iso hV] at h0
    have : v ⬝ᵥ (V *ᵥ w) = w ⬝ᵥ w := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    linarith
  have hc : 0 ≤ c ^ 2 := sq_nonneg c
  nlinarith

lemma aux_svt_L4 {r : ℕ} {U : Matrix (Fin n₁) (Fin r) ℝ} {V : Matrix (Fin n₂) (Fin r) ℝ}
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) {G : Mat n₁ n₂} (hG : aux_svt_opLe 1 G)
    {d : Fin r → ℝ} (hd : ∀ i, 0 ≤ d i) :
    frobInner G (U * diagonal d * Vᵀ) ≤ ∑ k, d k := by
  have expand : frobInner G (U * diagonal d * Vᵀ) =
      ∑ k, d k * ((fun i => U i k) ⬝ᵥ (G *ᵥ fun j => V j k)) := by
    unfold frobInner
    simp only [mul_apply, diagonal_apply, transpose_apply, dotProduct, mulVec, Finset.mul_sum,
      mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro i _
    conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro j _
    apply Finset.sum_congr rfl; intro k _
    ring
  rw [expand]
  apply Finset.sum_le_sum
  intro k _
  have hu : (fun i => U i k) ⬝ᵥ (fun i => U i k) = 1 := by
    have := congrFun (congrFun hU k) k
    simpa [mul_apply, dotProduct] using this
  have hv : (fun j => V j k) ⬝ᵥ (fun j => V j k) = 1 := by
    have := congrFun (congrFun hV k) k
    simpa [mul_apply, dotProduct] using this
  have hw := hG (fun j => V j k)
  rw [hv] at hw
  have h0 := aux_svt_dot_self_nonneg ((fun i => U i k) - (G *ᵥ fun j => V j k))
  rw [aux_svt_dot_sub_self, hu] at h0
  have : (fun i => U i k) ⬝ᵥ (G *ᵥ fun j => V j k) ≤ 1 := by nlinarith
  nlinarith [hd k]

lemma aux_svt_trace_diag {r : ℕ} {U : Matrix (Fin n₁) (Fin r) ℝ} {V : Matrix (Fin n₂) (Fin r) ℝ}
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) (a b : Fin r → ℝ) :
    frobInner (U * diagonal a * Vᵀ) (U * diagonal b * Vᵀ) = ∑ i, a i * b i := by
  rw [aux_svt_fi_trace]
  have : (U * diagonal a * Vᵀ)ᵀ * (U * diagonal b * Vᵀ) = V * (diagonal a * diagonal b * Vᵀ) := by
    simp only [transpose_mul, transpose_transpose, diagonal_transpose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᵀ U, hU, Matrix.one_mul]
  rw [this, Matrix.trace_mul_comm, Matrix.mul_assoc, hV, Matrix.mul_one, diagonal_mul_diagonal,
    trace_diagonal]

end aux

section eucl

variable {n₁ n₂ : ℕ}

lemma aux_svt_norm_sq_eq {ι : Type*} [Fintype ι] (x : EuclideanSpace ℝ ι) :
    ‖x‖ ^ 2 = WithLp.ofLp x ⬝ᵥ WithLp.ofLp x := by
  rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
  simp

lemma aux_svt_toE_apply (A : Mat n₁ n₂) (x : EuclideanSpace ℝ (Fin n₂)) :
    WithLp.ofLp (toEuclideanLin A x) = A *ᵥ WithLp.ofLp x := rfl

lemma aux_svt_opLe_iff (c : ℝ) (hc : 0 ≤ c) (G : Mat n₁ n₂) :
    aux_svt_opLe c G ↔ ∀ x : EuclideanSpace ℝ (Fin n₂), ‖toEuclideanLin G x‖ ≤ c * ‖x‖ := by
  constructor
  · intro h x
    have h1 := h (WithLp.ofLp x)
    rw [← aux_svt_toE_apply, ← aux_svt_norm_sq_eq, ← aux_svt_norm_sq_eq] at h1
    have : ‖toEuclideanLin G x‖ ^ 2 ≤ (c * ‖x‖) ^ 2 := by rw [mul_pow]; exact h1
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hc (norm_nonneg _))).mp this
  · intro h v
    have h1 := h (WithLp.toLp 2 v)
    have h2 : ‖toEuclideanLin G (WithLp.toLp 2 v)‖ ^ 2 ≤ (c * ‖WithLp.toLp 2 v‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h1 2
    rw [mul_pow, aux_svt_norm_sq_eq, aux_svt_norm_sq_eq, aux_svt_toE_apply] at h2
    simpa using h2

lemma aux_svt_K {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ (EuclideanSpace ℝ (Fin n₂)))
    (A B : Mat n₁ n₂) :
    frobInner A B = ∑ i, inner ℝ (toEuclideanLin A (b i)) (toEuclideanLin B (b i)) := by
  have hrow : ∀ (C : Mat n₁ n₂) (x : EuclideanSpace ℝ (Fin n₂)) (k : Fin n₁),
      (C *ᵥ WithLp.ofLp x) k = inner ℝ (WithLp.toLp 2 (C k)) x := by
    intro C x k
    rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [mulVec, dotProduct_comm]
  have hin : ∀ x : EuclideanSpace ℝ (Fin n₂), inner ℝ (toEuclideanLin A x) (toEuclideanLin B x)
      = ∑ k, inner ℝ (WithLp.toLp 2 (A k)) x * inner ℝ x (WithLp.toLp 2 (B k)) := by
    intro x
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [aux_svt_toE_apply, star_trivial, dotProduct]
    apply Finset.sum_congr rfl; intro k _
    rw [hrow, hrow, real_inner_comm x]; ring
  simp_rw [hin]
  rw [Finset.sum_comm]
  unfold frobInner
  apply Finset.sum_congr rfl; intro k _
  rw [b.sum_inner_mul_inner, EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, mul_comm]

lemma aux_svt_nuc_eq (Z : Mat n₁ n₂) :
    nuclearNorm Z = ∑ i : Fin n₂, ‖toEuclideanLin Z
      ((toEuclideanLin Z).isSymmetric_adjoint_comp_self.eigenvectorBasis
        finrank_euclideanSpace_fin i)‖ := by
  set T := toEuclideanLin Z
  have hn : Module.finrank ℝ (EuclideanSpace ℝ (Fin n₂)) = n₂ := finrank_euclideanSpace_fin
  have hsub : T.singularValues.support ⊆ Finset.range n₂ := by
    intro i hi
    rw [Finset.mem_range]
    by_contra h
    push Not at h
    rw [Finsupp.mem_support_iff, T.singularValues_of_finrank_le (by rw [hn]; exact h)] at hi
    exact hi rfl
  unfold nuclearNorm
  rw [Finsupp.sum_of_support_subset _ hsub _ (fun _ _ => rfl), Finset.sum_range]
  apply Finset.sum_congr rfl; intro i _
  rw [T.singularValues_fin hn i]
  set hT := T.isSymmetric_adjoint_comp_self
  set b := hT.eigenvectorBasis hn
  have h1 : ‖T (b i)‖ ^ 2 = hT.eigenvalues hn i := by
    rw [← real_inner_self_eq_norm_sq, ← LinearMap.adjoint_inner_left]
    have := hT.apply_eigenvectorBasis hn i
    simp only [LinearMap.comp_apply] at this
    rw [this, real_inner_smul_left, real_inner_self_eq_norm_sq, b.orthonormal.1 i]
    simp
  rw [← h1, Real.sqrt_sq (norm_nonneg _)]

lemma aux_svt_L1 {c : ℝ} (hc : 0 ≤ c) {G : Mat n₁ n₂} (hG : aux_svt_opLe c G) (Z : Mat n₁ n₂) :
    frobInner G Z ≤ c * nuclearNorm Z := by
  rw [aux_svt_opLe_iff c hc] at hG
  have hn : Module.finrank ℝ (EuclideanSpace ℝ (Fin n₂)) = n₂ := finrank_euclideanSpace_fin
  set b := (toEuclideanLin Z).isSymmetric_adjoint_comp_self.eigenvectorBasis hn
  rw [aux_svt_K b, aux_svt_nuc_eq, Finset.mul_sum]
  apply Finset.sum_le_sum; intro i _
  calc _ ≤ ‖toEuclideanLin G (b i)‖ * ‖toEuclideanLin Z (b i)‖ := real_inner_le_norm _ _
    _ ≤ c * ‖toEuclideanLin Z (b i)‖ := by
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        have := hG (b i); rwa [b.orthonormal.1 i, mul_one] at this

lemma aux_svt_L2 (Z : Mat n₁ n₂) :
    ∃ G : Mat n₁ n₂, aux_svt_opLe 1 G ∧ nuclearNorm Z ≤ frobInner G Z := by
  set T := toEuclideanLin Z with hTdef
  have hn : Module.finrank ℝ (EuclideanSpace ℝ (Fin n₂)) = n₂ := finrank_euclideanSpace_fin
  set hT := T.isSymmetric_adjoint_comp_self
  set b := hT.eigenvectorBasis hn
  set p : Fin n₂ → EuclideanSpace ℝ (Fin n₁) := fun i => ‖T (b i)‖⁻¹ • T (b i) with hp
  set G' := b.toBasis.constr ℝ p
  have hG'b : ∀ i, G' (b i) = p i := by
    intro i
    have := b.toBasis.constr_basis ℝ p i
    rwa [OrthonormalBasis.coe_toBasis] at this
  have horth : ∀ i j, i ≠ j → inner ℝ (T (b i)) (T (b j)) = 0 := by
    intro i j hij
    rw [← LinearMap.adjoint_inner_left]
    have := hT.apply_eigenvectorBasis hn i
    simp only [LinearMap.comp_apply] at this
    rw [this, real_inner_smul_left, b.orthonormal.2 hij, mul_zero]
  have hp_orth : ∀ i j, i ≠ j → inner ℝ (p i) (p j) = 0 := by
    intro i j hij
    simp only [hp, real_inner_smul_left, real_inner_smul_right, horth i j hij, mul_zero]
  have hp_norm : ∀ i, inner ℝ (p i) (p i) ≤ 1 := by
    intro i
    rw [real_inner_self_eq_norm_sq]
    simp only [hp, norm_smul, norm_inv, norm_norm]
    rcases eq_or_ne ‖T (b i)‖ 0 with h | h
    · simp [h]
    · rw [inv_mul_cancel₀ h]; norm_num
  refine ⟨toEuclideanLin.symm G', ?_, ?_⟩
  · rw [aux_svt_opLe_iff 1 zero_le_one]
    intro x
    rw [LinearEquiv.apply_symm_apply, one_mul]
    have hx : G' x = ∑ i, inner ℝ (b i) x • p i := by
      conv_lhs => rw [← b.sum_repr' x]
      rw [map_sum]; simp [map_smul, hG'b]
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq, hx, ← b.sum_inner_mul_inner x x]
    simp only [inner_sum, sum_inner, real_inner_smul_left, real_inner_smul_right]
    apply Finset.sum_le_sum; intro i _
    rw [Finset.sum_eq_single i (fun j _ hj => by rw [hp_orth j i hj]; ring) (by simp),
      real_inner_comm x (b i)]
    have h1 := hp_norm i
    have h2 := mul_self_nonneg (inner ℝ (b i) x)
    nlinarith
  · have hN : nuclearNorm Z = ∑ i, ‖T (b i)‖ := aux_svt_nuc_eq Z
    rw [aux_svt_K b, hN, ← hTdef]
    apply le_of_eq
    apply Finset.sum_congr rfl; intro i _
    rw [LinearEquiv.apply_symm_apply, hG'b]
    simp only [hp, real_inner_smul_left]
    rw [real_inner_self_eq_norm_sq]
    rcases eq_or_ne ‖T (b i)‖ 0 with h | h
    · simp [h]
    · field_simp

end eucl


section prox

variable {n₁ n₂ : ℕ}

lemma aux_svt_prox {τ : ℝ} (hτ : 0 < τ) {Y X : Mat n₁ n₂} (h : IsShrink τ Y X) (Z : Mat n₁ n₂) :
    fτ τ X - frobInner Y X + 1 / 2 * frobInner (Z - X) (Z - X) ≤ fτ τ Z - frobInner Y Z := by
  obtain ⟨r, U, σ, V, ⟨hU, hV, hσ, hY⟩, hX⟩ := h
  set d : Fin r → ℝ := fun i => max (σ i - τ) 0 with hd
  set g : Fin r → ℝ := fun i => σ i - d i with hg
  have hW : Y - X = U * diagonal g * Vᵀ := by
    rw [hY, hX, ← Matrix.sub_mul, ← Matrix.mul_sub, diagonal_sub]
  have hgb : ∀ i, 0 ≤ g i ∧ g i ≤ τ := by
    intro i; simp only [hg, hd]; constructor
    · have := hσ i
      rcases le_total (σ i - τ) 0 with h | h
      · rw [max_eq_right h]; linarith
      · rw [max_eq_left h]; linarith
    · have := le_max_left (σ i - τ) 0; linarith
  have hdn : ∀ i, 0 ≤ d i := fun i => le_max_right _ _
  have hi : frobInner (Y - X) Z ≤ τ * nuclearNorm Z := by
    rw [hW]; exact aux_svt_L1 hτ.le (aux_svt_L3 hU hV hgb) Z
  have hii : τ * nuclearNorm X ≤ frobInner (Y - X) X := by
    obtain ⟨G, hG, hNG⟩ := aux_svt_L2 X
    have h1 : nuclearNorm X ≤ ∑ k, d k := by
      refine hNG.trans ?_
      rw [hX]; exact aux_svt_L4 hU hV hG hdn
    have h2 : frobInner (Y - X) X = ∑ k, τ * d k := by
      rw [hW, hX, aux_svt_trace_diag hU hV]
      apply Finset.sum_congr rfl; intro k _
      simp only [hg, hd]
      rcases le_total (σ k - τ) 0 with h | h
      · rw [max_eq_right h]; ring
      · rw [max_eq_left h]; ring
    rw [h2, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left h1 hτ.le
  have e : frobInner (Z - X) (Z - X) = frobInner Z Z - 2 * frobInner X Z + frobInner X X := by
    rw [aux_svt_fi_sub_left, aux_svt_fi_sub_right, aux_svt_fi_sub_right, aux_svt_fi_comm Z X]; ring
  rw [aux_svt_fi_sub_left] at hi hii
  unfold fτ
  rw [aux_svt_frobNorm_sq, aux_svt_frobNorm_sq, e]
  linarith

end prox

section svdexist

variable {n₁ n₂ : ℕ}

/-- Every real matrix has a reduced SVD in the sense of `IsReducedSVD`. -/
lemma aux_swd_exists_svd (Y : Mat n₁ n₂) :
    ∃ (r : ℕ) (U : Matrix (Fin n₁) (Fin r) ℝ) (σ : Fin r → ℝ) (V : Matrix (Fin n₂) (Fin r) ℝ),
      IsReducedSVD Y r U σ V := by
  have hM : (Yᵀ * Y).IsHermitian := by
    simpa [conjTranspose_eq_transpose_of_trivial] using isHermitian_conjTranspose_mul_self Y
  have hpsd : (Yᵀ * Y).PosSemidef := by
    simpa [conjTranspose_eq_transpose_of_trivial] using posSemidef_conjTranspose_mul_self Y
  set P : Matrix (Fin n₂) (Fin n₂) ℝ := (hM.eigenvectorUnitary : Matrix (Fin n₂) (Fin n₂) ℝ)
    with hP
  have hPP : Pᵀ * P = 1 := by
    have := Unitary.coe_star_mul_self hM.eigenvectorUnitary
    simpa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using this
  have hPP' : P * Pᵀ = 1 := by
    have := Unitary.coe_mul_star_self hM.eigenvectorUnitary
    simpa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using this
  have hD : Pᵀ * (Yᵀ * Y) * P = diagonal hM.eigenvalues := by
    have := hM.conjStarAlgAut_star_eigenvectorUnitary
    simpa [Unitary.conjStarAlgAut_star_apply, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial] using this
  set lam := hM.eigenvalues with hlam
  have hnn : ∀ k, 0 ≤ lam k := fun k => hpsd.eigenvalues_nonneg k
  set W : Matrix (Fin n₁) (Fin n₂) ℝ := Y * P with hWdef
  have hWW : Wᵀ * W = diagonal lam := by
    rw [hWdef, transpose_mul, ← hD]; simp only [Matrix.mul_assoc]
  have hWWe : ∀ k l, ∑ a, W a k * W a l = if k = l then lam k else 0 := by
    intro k l
    have := congrFun (congrFun hWW k) l
    simp only [mul_apply, transpose_apply, diagonal_apply] at this
    exact this
  have hcol0 : ∀ k, ¬ 0 < lam k → ∀ a, W a k = 0 := by
    intro k hk a
    have hk0 : lam k = 0 := le_antisymm (not_lt.mp hk) (hnn k)
    have h := hWWe k k
    rw [if_pos rfl, hk0] at h
    have hsq : ∑ a, W a k ^ 2 = 0 := by simpa [sq] using h
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ => sq_nonneg (W a k))).mp hsq a
      (Finset.mem_univ a)
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
  set Sset : Finset (Fin n₂) := Finset.univ.filter (fun k => 0 < lam k) with hS
  set r := Sset.card
  set e : Fin r ≃ Sset := Sset.equivFin.symm
  set f : Fin r → Fin n₂ := fun i => (e i : Fin n₂) with hf
  have hfinj : ∀ i j, f i = f j ↔ i = j := by
    intro i j
    constructor
    · intro h; exact e.injective (Subtype.ext h)
    · intro h; rw [h]
  have hfpos : ∀ i, 0 < lam (f i) := by
    intro i
    have := (e i).2
    simp only [hS, Finset.mem_filter] at this
    exact this.2
  set σ : Fin r → ℝ := fun i => Real.sqrt (lam (f i)) with hσ
  have hσpos : ∀ i, 0 < σ i := fun i => Real.sqrt_pos.mpr (hfpos i)
  have hσsq : ∀ i, σ i * σ i = lam (f i) := fun i => Real.mul_self_sqrt (hnn _)
  set V : Matrix (Fin n₂) (Fin r) ℝ := fun b i => P b (f i) with hV
  set U : Matrix (Fin n₁) (Fin r) ℝ := fun a i => W a (f i) / σ i with hU
  refine ⟨r, U, σ, V, ?_, ?_, hσpos, ?_⟩
  · ext i j
    rw [mul_apply, one_apply]
    simp only [transpose_apply]
    show ∑ a, W a (f i) / σ i * (W a (f j) / σ j) = if i = j then 1 else 0
    have : ∑ a, W a (f i) / σ i * (W a (f j) / σ j) =
        (∑ a, W a (f i) * W a (f j)) / (σ i * σ j) := by
      rw [Finset.sum_div]; apply Finset.sum_congr rfl; intro a _; field_simp
    rw [this, hWWe]
    by_cases hij : i = j
    · subst hij
      rw [if_pos rfl, if_pos rfl, hσsq, div_self (hfpos i).ne']
    · rw [if_neg (by rwa [hfinj]), if_neg hij, zero_div]
  · ext i j
    have := congrFun (congrFun hPP (f i)) (f j)
    simp only [mul_apply, transpose_apply, one_apply] at this
    rw [mul_apply, one_apply]
    simp only [transpose_apply]
    show ∑ b, P b (f i) * P b (f j) = if i = j then 1 else 0
    rw [this]
    by_cases hij : i = j
    · subst hij; simp
    · rw [if_neg (by rwa [hfinj]), if_neg hij]
  · -- Y = W Pᵀ, and the columns of W outside the support vanish
    have hY : Y = W * Pᵀ := by rw [hWdef, Matrix.mul_assoc, hPP', Matrix.mul_one]
    ext a b
    have lhs : Y a b = ∑ k, W a k * P b k := by
      conv_lhs => rw [hY]
      simp only [mul_apply, transpose_apply]
    have hsub : ∑ k, W a k * P b k = ∑ k ∈ Sset, W a k * P b k := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro k _ hk
      have : ¬ 0 < lam k := by simpa [hS] using hk
      rw [hcol0 k this a, zero_mul]
    have rhs : (U * diagonal σ * Vᵀ) a b = ∑ i, W a (f i) * P b (f i) := by
      rw [mul_apply]
      simp only [mul_diagonal, transpose_apply]
      show ∑ i, W a (f i) / σ i * σ i * P b (f i) = _
      apply Finset.sum_congr rfl
      intro i _
      field_simp [(hσpos i).ne']
    rw [lhs, hsub, rhs, ← Finset.sum_coe_sort Sset]
    exact (Equiv.sum_comp e (fun s : Sset => W a s * P b s)).symm

end svdexist

end CaiCandesShen.Convergence

open CaiCandesShen.Convergence Matrix in
theorem solution {n₁ n₂ : ℕ} (τ : ℝ) (hτ : 0 ≤ τ) (Y : Mat n₁ n₂) :
    ∃! X : Mat n₁ n₂, IsShrink τ Y X := by
  obtain ⟨r, U, σ, V, hsvd⟩ := aux_swd_exists_svd Y
  refine ⟨U * Matrix.diagonal (fun i => max (σ i - τ) 0) * Vᵀ, ⟨r, U, σ, V, hsvd, rfl⟩, ?_⟩
  set X0 := U * Matrix.diagonal (fun i => max (σ i - τ) 0) * Vᵀ
  have hX0 : IsShrink τ Y X0 := ⟨r, U, σ, V, hsvd, rfl⟩
  intro X hX
  rcases hτ.eq_or_lt with h0 | hpos
  · -- τ = 0: every shrink equals Y
    have hid : ∀ Z, IsShrink τ Y Z → Z = Y := by
      rintro Z ⟨r2, U2, s2, V2, ⟨-, -, hs2, hY2⟩, hZ⟩
      rw [hZ, hY2, ← h0]
      congr 2
      congr 1
      funext i
      simp [(hs2 i).le]
    rw [hid X hX, hid X0 hX0]
  · have h1 := aux_svt_prox hpos hX X0
    have h2 := aux_svt_prox hpos hX0 X
    have e : frobInner (X0 - X) (X0 - X) = frobInner (X - X0) (X - X0) := by
      unfold frobInner
      apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro j _
      simp only [Matrix.sub_apply]; ring
    have hle : frobInner (X - X0) (X - X0) ≤ 0 := by linarith
    have h0' : frobInner (X - X0) (X - X0) = 0 := le_antisymm hle (aux_svt_fi_self_nonneg _)
    exact sub_eq_zero.mp (aux_svt_fi_self_eq_zero h0')
