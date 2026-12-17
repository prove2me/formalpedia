-- Prove2me | solution 1 for CaiCandesShen.Convergence.shrink_eq_prox
-- status  : ACCEPTED   (prove)
-- author  : @soRaX-dot-curiou5
-- created : 2026-12-07T10:22:04.579582+00:00
-- url     : https://prove2.me/submissions/f5733bdd-c12a-45f2-acea-faa3a5e9a9f0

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

section proxobj

variable {n₁ n₂ : ℕ}

lemma aux_sep_expand (Z Y : Mat n₁ n₂) :
    frobNorm (Z - Y) ^ 2 = frobInner Z Z - 2 * frobInner Y Z + frobInner Y Y := by
  rw [aux_svt_frobNorm_sq]
  unfold frobInner
  simp only [Matrix.sub_apply, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  ring

/-- For a shrink `X` of `Y` (any `τ ≥ 0`), the prox objective satisfies
`obj X + ½‖Z - X‖² ≤ obj Z` for every `Z`. -/
lemma aux_sep_key {τ : ℝ} (hτ : 0 ≤ τ) {Y X : Mat n₁ n₂} (h : IsShrink τ Y X) (Z : Mat n₁ n₂) :
    1 / 2 * frobNorm (X - Y) ^ 2 + τ * nuclearNorm X + 1 / 2 * frobInner (Z - X) (Z - X) ≤
      1 / 2 * frobNorm (Z - Y) ^ 2 + τ * nuclearNorm Z := by
  rcases hτ.eq_or_lt with h0 | hpos
  · -- τ = 0: X = Y
    have hXY : X = Y := by
      obtain ⟨r2, U2, s2, V2, ⟨-, -, hs2, hY2⟩, hZ⟩ := h
      rw [hZ, hY2, ← h0]
      congr 2
      congr 1
      funext i
      simp [(hs2 i).le]
    subst hXY
    rw [← h0, sub_self]
    have : frobNorm (0 : Mat n₁ n₂) ^ 2 = 0 := by
      rw [aux_svt_frobNorm_sq]; unfold frobInner; simp
    rw [this, aux_svt_frobNorm_sq]
    linarith
  · have hp := aux_svt_prox hpos h Z
    unfold fτ at hp
    rw [aux_sep_expand, aux_sep_expand]
    rw [aux_svt_frobNorm_sq, aux_svt_frobNorm_sq] at hp
    linarith

end proxobj

end CaiCandesShen.Convergence

open CaiCandesShen.Convergence Matrix in
theorem solution {n₁ n₂ : ℕ} (τ : ℝ) (hτ : 0 ≤ τ) (Y X : Mat n₁ n₂)
    (hX : IsShrink τ Y X) :
    (∀ X' : Mat n₁ n₂,
        1 / 2 * frobNorm (X - Y) ^ 2 + τ * nuclearNorm X ≤
          1 / 2 * frobNorm (X' - Y) ^ 2 + τ * nuclearNorm X') ∧
    (∀ X' : Mat n₁ n₂,
        (∀ X'' : Mat n₁ n₂,
          1 / 2 * frobNorm (X' - Y) ^ 2 + τ * nuclearNorm X' ≤
            1 / 2 * frobNorm (X'' - Y) ^ 2 + τ * nuclearNorm X'') → X' = X) := by
  constructor
  · intro X'
    have := aux_sep_key hτ hX X'
    have := aux_svt_fi_self_nonneg (X' - X)
    linarith
  · intro X' hmin
    have h1 := aux_sep_key hτ hX X'
    have h2 := hmin X
    have hle : frobInner (X' - X) (X' - X) ≤ 0 := by linarith
    have h0 : frobInner (X' - X) (X' - X) = 0 := le_antisymm hle (aux_svt_fi_self_nonneg _)
    exact sub_eq_zero.mp (aux_svt_fi_self_eq_zero h0)
