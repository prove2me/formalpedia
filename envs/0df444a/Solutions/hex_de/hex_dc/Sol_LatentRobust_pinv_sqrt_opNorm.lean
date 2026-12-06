-- Prove2me | solution 1 for LatentRobust.pinv_sqrt_opNorm
-- status  : ACCEPTED   (prove)
-- author  : @domodus
-- created : 2026-12-05T20:19:08.893688+00:00
-- url     : https://prove2.me/submissions/c5d83b64-13d0-4736-a195-9b2e3b65eb21

import Mathlib
import Definitions.hex_35.hex_49.Def_LatentRobust_pinv
import Definitions.hex_53.hex_1a.Def_LatentRobust_sigmaMin
import Definitions.hex_15.hex_75.Def_LatentRobust_lpNorm

-- vendored from Solutions.Lib.LatentLinAlg
section Solutions_Lib_LatentLinAlg

/-! Linear algebra for the latent-model mission (arXiv:2110.11950, Javanmard-Mehrabi):
the Moore-Penrose inverse of `W Wᵀ` for a full-column-rank `W` in closed form, and the
smallest singular value as a Rayleigh-quotient bound. Own proofs (no port). -/

namespace P2mLib.Latent

open LatentRobust Matrix

section pinv

variable {m n : ℕ}

/-- The four Penrose equations determine `X` uniquely. -/
lemma isMoorePenrose_unique {A : Matrix (Fin m) (Fin n) ℝ} {X Y : Matrix (Fin n) (Fin m) ℝ}
    (hX : IsMoorePenrose A X) (hY : IsMoorePenrose A Y) : X = Y := by
  obtain ⟨hx1, hx2, hx3, hx4⟩ := hX
  obtain ⟨hy1, hy2, hy3, hy4⟩ := hY
  have h1 : A * X = A * Y := by
    calc A * X = (A * Y * A) * X := by rw [hy1]
      _ = (A * Y) * (A * X) := by simp only [Matrix.mul_assoc]
      _ = (A * Y)ᵀ * (A * X)ᵀ := by rw [hy3, hx3]
      _ = (A * X * (A * Y))ᵀ := (Matrix.transpose_mul _ _).symm
      _ = (A * Y)ᵀ := by rw [← Matrix.mul_assoc, hx1]
      _ = A * Y := hy3
  have h2 : X * A = Y * A := by
    calc X * A = X * (A * Y * A) := by rw [hy1]
      _ = (X * A) * (Y * A) := by simp only [Matrix.mul_assoc]
      _ = (X * A)ᵀ * (Y * A)ᵀ := by rw [hy4, hx4]
      _ = (Y * A * (X * A))ᵀ := (Matrix.transpose_mul _ _).symm
      _ = (Y * A)ᵀ := by
        rw [show Y * A * (X * A) = Y * (A * X * A) by simp only [Matrix.mul_assoc], hx1]
      _ = Y * A := hy4
  calc X = X * A * X := hx2.symm
    _ = Y * A * X := by rw [h2]
    _ = Y * (A * X) := Matrix.mul_assoc _ _ _
    _ = Y * (A * Y) := by rw [h1]
    _ = Y * A * Y := (Matrix.mul_assoc _ _ _).symm
    _ = Y := hy2

lemma pinv_eq_of_isMoorePenrose {A : Matrix (Fin m) (Fin n) ℝ} {X : Matrix (Fin n) (Fin m) ℝ}
    (h : IsMoorePenrose A X) : pinv A = X :=
  isMoorePenrose_unique (Classical.epsilon_spec (p := IsMoorePenrose A) ⟨X, h⟩) h

end pinv

section rank

variable {d k : ℕ} (W : Matrix (Fin d) (Fin k) ℝ)

lemma eq_zero_of_rank_eq (hW : W.rank = k) {v : Fin k → ℝ} (hv : W.mulVec v = 0) : v = 0 := by
  have h := LinearMap.finrank_range_add_finrank_ker W.mulVecLin
  have hr : Module.finrank ℝ (LinearMap.range W.mulVecLin) = k := hW
  simp only [Module.finrank_fin_fun, hr] at h
  have hk : Module.finrank ℝ (LinearMap.ker W.mulVecLin) = 0 := by omega
  have : LinearMap.ker W.mulVecLin = ⊥ := Submodule.finrank_eq_zero.mp hk
  have hmem : v ∈ LinearMap.ker W.mulVecLin := by simpa using hv
  rw [this] at hmem
  simpa using hmem

lemma dot_gram (v : Fin k → ℝ) : v ⬝ᵥ (Wᵀ * W) *ᵥ v = (W *ᵥ v) ⬝ᵥ (W *ᵥ v) := by
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

lemma isUnit_gram (hW : W.rank = k) : IsUnit (Wᵀ * W) := by
  rw [← Matrix.mulVec_injective_iff_isUnit]
  intro u v huv
  have key : ∀ w, (Wᵀ * W).mulVec w = 0 → w = 0 := by
    intro w hw
    have : W.mulVec w ⬝ᵥ W.mulVec w = 0 := by
      rw [← dot_gram, hw, dotProduct_zero]
    exact eq_zero_of_rank_eq W hW (dotProduct_self_eq_zero.mp this)
  have : (Wᵀ * W).mulVec (u - v) = 0 := by rw [Matrix.mulVec_sub, huv, sub_self]
  exact sub_eq_zero.mp (key _ this)


/-- `Σ† = W (WᵀW)⁻² Wᵀ` for `Σ = W Wᵀ`, `W` of full column rank. -/
lemma pinv_gram (hW : W.rank = k) :
    pinv (W * Wᵀ) = W * (Wᵀ * W)⁻¹ * (Wᵀ * W)⁻¹ * Wᵀ := by
  have hU := isUnit_gram W hW
  have e1 : Wᵀ * W * (Wᵀ * W)⁻¹ = 1 := Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hU)
  have e2 : (Wᵀ * W)⁻¹ * (Wᵀ * W) = 1 := Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hU)
  have e3 : ((Wᵀ * W)⁻¹)ᵀ = (Wᵀ * W)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, Matrix.transpose_mul, Matrix.transpose_transpose]
  set Ai := (Wᵀ * W)⁻¹
  have hSX : W * Wᵀ * (W * Ai * Ai * Wᵀ) = W * Ai * Wᵀ := by
    have : W * Wᵀ * (W * Ai * Ai * Wᵀ) = W * (Wᵀ * W * Ai) * Ai * Wᵀ := by
      simp only [Matrix.mul_assoc]
    rw [this, e1]; simp [Matrix.mul_assoc]
  have hXS : W * Ai * Ai * Wᵀ * (W * Wᵀ) = W * Ai * Wᵀ := by
    have : W * Ai * Ai * Wᵀ * (W * Wᵀ) = W * Ai * (Ai * (Wᵀ * W)) * Wᵀ := by
      simp only [Matrix.mul_assoc]
    rw [this, e2]; simp [Matrix.mul_assoc]
  have hP : (W * Ai * Wᵀ)ᵀ = W * Ai * Wᵀ := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, e3,
      Matrix.mul_assoc]
  apply pinv_eq_of_isMoorePenrose
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hSX]
    have : W * Ai * Wᵀ * (W * Wᵀ) = W * (Ai * (Wᵀ * W)) * Wᵀ := by simp only [Matrix.mul_assoc]
    rw [this, e2]; simp
  · rw [hXS]
    have : W * Ai * Wᵀ * (W * Ai * Ai * Wᵀ) = W * Ai * (Wᵀ * W * Ai) * Ai * Wᵀ := by
      simp only [Matrix.mul_assoc]
    rw [this, e1]; simp [Matrix.mul_assoc]
  · rw [hSX]; exact hP
  · rw [hXS]; exact hP

end rank


section sigma

variable {d k : ℕ} (W : Matrix (Fin d) (Fin k) ℝ)

open scoped InnerProductSpace

lemma dot_self_eq {n : ℕ} (u : Fin n → ℝ) :
    u ⬝ᵥ u = ‖(WithLp.toLp 2 u : EuclideanSpace ℝ (Fin n))‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, sq]

private lemma finrank_euclid : Module.finrank ℝ (EuclideanSpace ℝ (Fin k)) = k := by simp

/-- The eigenvalue of `TᵀT` behind `sigmaMin`. -/
private lemma sigmaMin_sq (hk : 1 ≤ k) :
    sigmaMin W ^ 2 = (Matrix.toEuclideanLin W).isSymmetric_adjoint_comp_self.eigenvalues
      finrank_euclid ⟨k - 1, by omega⟩ := by
  unfold sigmaMin
  exact (Matrix.toEuclideanLin W).sq_singularValues_of_lt finrank_euclid (by omega)

/-- Rayleigh bound: `σ_min(W)² ‖v‖² ≤ ‖Wv‖²`. -/
lemma sigmaMin_sq_le (hk : 1 ≤ k) (v : Fin k → ℝ) :
    sigmaMin W ^ 2 * (v ⬝ᵥ v) ≤ (W *ᵥ v) ⬝ᵥ (W *ᵥ v) := by
  set T := Matrix.toEuclideanLin W
  have hT := T.isSymmetric_adjoint_comp_self
  set b := hT.eigenvectorBasis finrank_euclid
  set x : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 v
  have hTx : T x = WithLp.toLp 2 (W *ᵥ v) := by simp [T, x]
  have h1 : (W *ᵥ v) ⬝ᵥ (W *ᵥ v) = ⟪x, (LinearMap.adjoint T ∘ₗ T) x⟫_ℝ := by
    rw [LinearMap.comp_apply, LinearMap.adjoint_inner_right, hTx]
    simp [x, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    exact dot_self_eq _
  have h2 : v ⬝ᵥ v = ⟪x, x⟫_ℝ := by
    simp [x, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    exact dot_self_eq _
  have h3 : ∀ y : EuclideanSpace ℝ (Fin k), ∀ i,
      ⟪b i, (LinearMap.adjoint T ∘ₗ T) y⟫_ℝ = hT.eigenvalues finrank_euclid i * ⟪b i, y⟫_ℝ := by
    intro y i
    have := hT.eigenvectorBasis_apply_self_apply finrank_euclid y i
    simpa [OrthonormalBasis.repr_apply_apply] using this
  have h4 : ⟪x, (LinearMap.adjoint T ∘ₗ T) x⟫_ℝ =
      ∑ i, hT.eigenvalues finrank_euclid i * (⟪b i, x⟫_ℝ * ⟪b i, x⟫_ℝ) := by
    rw [← b.sum_inner_mul_inner x ((LinearMap.adjoint T ∘ₗ T) x)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [h3, real_inner_comm x (b i)]; ring
  have h5 : ⟪x, x⟫_ℝ = ∑ i, ⟪b i, x⟫_ℝ * ⟪b i, x⟫_ℝ := by
    rw [← b.sum_inner_mul_inner x x]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [real_inner_comm x (b i)]
  rw [h1, h2, h4, h5, sigmaMin_sq W hk, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have hle := hT.eigenvalues_antitone finrank_euclid
    (show i ≤ (⟨k - 1, by omega⟩ : Fin k) from Nat.le_sub_one_of_lt i.2)
  nlinarith [mul_self_nonneg ⟪b i, x⟫_ℝ]

/-- The last eigenvector of `WᵀW` attains the bound. -/
lemma exists_sigmaMin_eigvec (hk : 1 ≤ k) :
    ∃ v : Fin k → ℝ, v ≠ 0 ∧ (Wᵀ * W) *ᵥ v = sigmaMin W ^ 2 • v := by
  set T := Matrix.toEuclideanLin W
  have hT := T.isSymmetric_adjoint_comp_self
  set i : Fin k := ⟨k - 1, by omega⟩
  have hev := hT.hasEigenvector_eigenvectorBasis finrank_euclid i
  refine ⟨(hT.eigenvectorBasis finrank_euclid i).ofLp, ?_, ?_⟩
  · intro h
    exact hev.2 (by ext j; simpa using congrFun h j)
  · have hmem := Module.End.mem_eigenspace_iff.mp hev.1
    rw [← sigmaMin_sq W hk] at hmem
    have hadj : LinearMap.adjoint T = Matrix.toEuclideanLin Wᵀ := by
      rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
        Matrix.conjTranspose_eq_transpose_of_trivial]
    have key : ∀ y : EuclideanSpace ℝ (Fin k),
        (Wᵀ * W) *ᵥ y.ofLp = ((LinearMap.adjoint T ∘ₗ T) y).ofLp := by
      intro y
      simp [hadj, T, Matrix.mulVec_mulVec]
    rw [key, hmem]
    simp

end sigma


section norms

variable {n : ℕ}

lemma dotProduct_self_nonneg' (v : Fin n → ℝ) : 0 ≤ v ⬝ᵥ v :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)

/-- `lpNorm 2` is the Euclidean norm. -/
lemma lpNorm_two_eq (v : Fin n → ℝ) : lpNorm 2 v = Real.sqrt (v ⬝ᵥ v) := by
  unfold lpNorm
  rw [Real.sqrt_eq_rpow]
  congr 1
  simp [dotProduct, sq_abs, Real.rpow_two, sq]

lemma norm_toLp_eq_lpNorm (u : Fin n → ℝ) :
    ‖(WithLp.toLp 2 u : EuclideanSpace ℝ (Fin n))‖ = lpNorm 2 u := by
  rw [lpNorm_two_eq, dot_self_eq, Real.sqrt_sq (norm_nonneg _)]

lemma lpNorm_two_sq (v : Fin n → ℝ) : lpNorm 2 v ^ 2 = v ⬝ᵥ v := by
  rw [lpNorm_two_eq, Real.sq_sqrt (dotProduct_self_nonneg' v)]

lemma lpNorm_two_nonneg (v : Fin n → ℝ) : 0 ≤ lpNorm 2 v := by
  rw [lpNorm_two_eq]; exact Real.sqrt_nonneg _

lemma dotProduct_sq_le (u v : Fin n → ℝ) : (u ⬝ᵥ v) ^ 2 ≤ (u ⬝ᵥ u) * (v ⬝ᵥ v) := by
  simpa [dotProduct, sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v

/-- Cauchy-Schwarz for `lpNorm 2`. -/
lemma abs_dotProduct_le (u v : Fin n → ℝ) : |u ⬝ᵥ v| ≤ lpNorm 2 u * lpNorm 2 v := by
  apply abs_le_of_sq_le_sq _ (mul_nonneg (lpNorm_two_nonneg u) (lpNorm_two_nonneg v))
  rw [mul_pow, lpNorm_two_sq, lpNorm_two_sq]
  exact dotProduct_sq_le u v

end norms

section gramBound

variable {d k : ℕ} (W : Matrix (Fin d) (Fin k) ℝ)

lemma sigmaMin_pos (hk : 1 ≤ k) (hW : W.rank = k) : 0 < sigmaMin W := by
  obtain ⟨v, hv0, hv⟩ := exists_sigmaMin_eigvec W hk
  have hnn : 0 ≤ sigmaMin W := LinearMap.singularValues_nonneg _ _
  rcases hnn.lt_or_eq with h | h
  · exact h
  · exfalso
    rw [← h] at hv
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_smul] at hv
    have : (W *ᵥ v) ⬝ᵥ (W *ᵥ v) = 0 := by rw [← dot_gram, hv, dotProduct_zero]
    exact hv0 (eq_zero_of_rank_eq W hW (dotProduct_self_eq_zero.mp this))

/-- If `WᵀW v = m` then `σ_min² ‖Wv‖² ≤ ‖m‖²`. -/
lemma sigmaMin_sq_mul_le (hk : 1 ≤ k) (v m : Fin k → ℝ) (h : (Wᵀ * W) *ᵥ v = m) :
    sigmaMin W ^ 2 * ((W *ᵥ v) ⬝ᵥ (W *ᵥ v)) ≤ m ⬝ᵥ m := by
  set a := (W *ᵥ v) ⬝ᵥ (W *ᵥ v) with ha
  have h1 : a = v ⬝ᵥ m := by rw [ha, ← dot_gram, h]
  have h2 := sigmaMin_sq_le W hk v
  have h3 : a ^ 2 ≤ (v ⬝ᵥ v) * (m ⬝ᵥ m) := by rw [h1]; exact dotProduct_sq_le v m
  have ha0 : 0 ≤ a := dotProduct_self_nonneg' _
  have hs : 0 ≤ sigmaMin W ^ 2 := sq_nonneg _
  have hm : 0 ≤ m ⬝ᵥ m := dotProduct_self_nonneg' _
  rcases ha0.lt_or_eq with hpos | hz
  · have h4 : a * (sigmaMin W ^ 2 * a) ≤ a * (m ⬝ᵥ m) :=
      calc a * (sigmaMin W ^ 2 * a) = sigmaMin W ^ 2 * a ^ 2 := by ring
        _ ≤ sigmaMin W ^ 2 * ((v ⬝ᵥ v) * (m ⬝ᵥ m)) := mul_le_mul_of_nonneg_left h3 hs
        _ = (sigmaMin W ^ 2 * (v ⬝ᵥ v)) * (m ⬝ᵥ m) := by ring
        _ ≤ a * (m ⬝ᵥ m) := mul_le_mul_of_nonneg_right h2 hm
    exact le_of_mul_le_mul_left h4 hpos
  · rw [← hz]; simpa using hm

end gramBound


section pinvForms

variable {d k : ℕ} (W : Matrix (Fin d) (Fin k) ℝ)

private lemma gram_inv_mul (hW : W.rank = k) : Wᵀ * W * (Wᵀ * W)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_gram W hW))

private lemma gram_inv_transpose : ((Wᵀ * W)⁻¹)ᵀ = (Wᵀ * W)⁻¹ := by
  rw [Matrix.transpose_nonsing_inv, Matrix.transpose_mul, Matrix.transpose_transpose]

lemma dot_mulVec_transpose (z : Fin k → ℝ) (y : Fin d → ℝ) :
    (W *ᵥ z) ⬝ᵥ y = z ⬝ᵥ (Wᵀ *ᵥ y) := by
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

lemma gram_mulVec_inv (hW : W.rank = k) (m : Fin k → ℝ) :
    (Wᵀ * W) *ᵥ ((Wᵀ * W)⁻¹ *ᵥ m) = m := by
  rw [Matrix.mulVec_mulVec, gram_inv_mul W hW, Matrix.one_mulVec]

lemma inv_gram_mulVec (hW : W.rank = k) (m : Fin k → ℝ) :
    (Wᵀ * W)⁻¹ *ᵥ ((Wᵀ * W) *ᵥ m) = m := by
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _
    ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_gram W hW)), Matrix.one_mulVec]

lemma inv_gram_mulVec' (hW : W.rank = k) (m : Fin k → ℝ) :
    (Wᵀ * W)⁻¹ *ᵥ ((Wᵀ * W) *ᵥ m) = m := inv_gram_mulVec W hW m

/-- `Σ† = Bᵀ B` with `B = (WᵀW)⁻¹ Wᵀ`. -/
lemma pinv_eq_gram (hW : W.rank = k) :
    pinv (W * Wᵀ) = ((Wᵀ * W)⁻¹ * Wᵀ)ᵀ * ((Wᵀ * W)⁻¹ * Wᵀ) := by
  rw [pinv_gram W hW, Matrix.transpose_mul, Matrix.transpose_transpose, gram_inv_transpose]
  simp only [Matrix.mul_assoc]

lemma pinv_mulVec_W (hW : W.rank = k) (μ : Fin k → ℝ) :
    pinv (W * Wᵀ) *ᵥ (W *ᵥ μ) = W *ᵥ ((Wᵀ * W)⁻¹ *ᵥ μ) := by
  rw [pinv_gram W hW]
  simp only [Matrix.mulVec_mulVec]
  have : Wᵀ * W = Wᵀ * W := rfl
  have h : W * (Wᵀ * W)⁻¹ * (Wᵀ * W)⁻¹ * Wᵀ * W = W * (Wᵀ * W)⁻¹ := by
    calc _ = W * (Wᵀ * W)⁻¹ * ((Wᵀ * W)⁻¹ * (Wᵀ * W)) := by simp only [Matrix.mul_assoc]
      _ = _ := by
        rw [Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_gram W hW)),
          Matrix.mul_one]
  rw [h]

/-- `(Wz)ᵀ Σ† (Wμ) = zᵀ μ`. -/
lemma dot_W_pinv (hW : W.rank = k) (z μ : Fin k → ℝ) :
    (W *ᵥ z) ⬝ᵥ (pinv (W * Wᵀ) *ᵥ (W *ᵥ μ)) = z ⬝ᵥ μ := by
  rw [pinv_mulVec_W W hW, dot_mulVec_transpose]
  have := gram_mulVec_inv W hW μ
  rw [← Matrix.mulVec_mulVec] at this
  rw [this]

end pinvForms


section sqrtPinv

variable {d k : ℕ} (W : Matrix (Fin d) (Fin k) ℝ)

private lemma sq_le_lpNorm {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) : a ≤ b :=
  (le_abs_self a).trans (abs_le_of_sq_le_sq h hb)

/-- `‖Σ† Wμ‖ ≤ ‖μ‖/σ_min(W)`. -/
lemma lpNorm_pinv_W_le (hk : 1 ≤ k) (hW : W.rank = k) (μ : Fin k → ℝ) :
    lpNorm 2 (pinv (W * Wᵀ) *ᵥ (W *ᵥ μ)) ≤ lpNorm 2 μ / sigmaMin W := by
  have hσ := sigmaMin_pos W hk hW
  rw [pinv_mulVec_W W hW, le_div_iff₀ hσ]
  have h := sigmaMin_sq_mul_le W hk ((Wᵀ * W)⁻¹ *ᵥ μ) μ (gram_mulVec_inv W hW μ)
  rw [← lpNorm_two_sq, ← lpNorm_two_sq] at h
  exact sq_le_lpNorm (lpNorm_two_nonneg _) (by nlinarith)

lemma pinv_posSemidef (hW : W.rank = k) : (pinv (W * Wᵀ)).PosSemidef := by
  rw [pinv_eq_gram W hW]
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_conjTranspose_mul_self ((Wᵀ * W)⁻¹ * Wᵀ)

section cfc
open scoped MatrixOrder

lemma cfc_sqrt_mul_self {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) (hS : S.PosSemidef) :
    cfc Real.sqrt S * cfc Real.sqrt S = S := by
  have h0 : 0 ≤ S := Matrix.nonneg_iff_posSemidef.mpr hS
  rw [← cfc_mul Real.sqrt Real.sqrt S]
  calc cfc (fun x => Real.sqrt x * Real.sqrt x) S = cfc (fun x : ℝ => x) S := by
        apply cfc_congr
        intro x hx
        exact Real.mul_self_sqrt (spectrum_nonneg_of_nonneg h0 hx)
    _ = S := cfc_id' ℝ S

lemma cfc_sqrt_transpose {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) :
    (cfc Real.sqrt S)ᵀ = cfc Real.sqrt S := by
  have : IsSelfAdjoint (cfc Real.sqrt S) := cfc_predicate _ _
  exact this

end cfc

/-- `‖Σ†^{1/2} x‖² = xᵀ Σ† x`. -/
lemma sqrt_pinv_dot (hW : W.rank = k) (x : Fin d → ℝ) :
    (cfc Real.sqrt (pinv (W * Wᵀ)) *ᵥ x) ⬝ᵥ (cfc Real.sqrt (pinv (W * Wᵀ)) *ᵥ x) =
      x ⬝ᵥ (pinv (W * Wᵀ) *ᵥ x) := by
  set S := pinv (W * Wᵀ)
  have h1 := cfc_sqrt_mul_self S (pinv_posSemidef W hW)
  have h2 := cfc_sqrt_transpose S
  have := dot_gram (cfc Real.sqrt S) x
  rw [h2, h1] at this
  exact this.symm

/-- `‖Σ†^{1/2} Wμ‖ = ‖μ‖`. -/
lemma lpNorm_sqrt_pinv_W (hW : W.rank = k) (μ : Fin k → ℝ) :
    lpNorm 2 (cfc Real.sqrt (pinv (W * Wᵀ)) *ᵥ (W *ᵥ μ)) = lpNorm 2 μ := by
  rw [lpNorm_two_eq, lpNorm_two_eq, sqrt_pinv_dot W hW, dot_W_pinv W hW]

/-- `xᵀ Σ† x = ‖(WᵀW)⁻¹ Wᵀ x‖²`. -/
lemma pinv_quad (hW : W.rank = k) (x : Fin d → ℝ) :
    x ⬝ᵥ (pinv (W * Wᵀ) *ᵥ x) =
      ((Wᵀ * W)⁻¹ *ᵥ (Wᵀ *ᵥ x)) ⬝ᵥ ((Wᵀ * W)⁻¹ *ᵥ (Wᵀ *ᵥ x)) := by
  rw [pinv_eq_gram W hW, dot_gram, ← Matrix.mulVec_mulVec]

/-- Upper bound for `‖Σ†^{1/2} x‖`. -/
lemma lpNorm_sqrt_pinv_le (hk : 1 ≤ k) (hW : W.rank = k) (x : Fin d → ℝ) :
    lpNorm 2 (cfc Real.sqrt (pinv (W * Wᵀ)) *ᵥ x) ≤ lpNorm 2 x / sigmaMin W := by
  have hσ := sigmaMin_pos W hk hW
  rw [le_div_iff₀ hσ]
  set v := (Wᵀ * W)⁻¹ *ᵥ (Wᵀ *ᵥ x) with hv
  have hAv : (Wᵀ * W) *ᵥ v = Wᵀ *ᵥ x := gram_mulVec_inv W hW _
  set b := (W *ᵥ v) ⬝ᵥ (W *ᵥ v) with hb
  have hb1 : b = (W *ᵥ v) ⬝ᵥ x := by
    rw [hb, ← dot_gram, hAv, dot_mulVec_transpose W v x]
  have hb0 : 0 ≤ b := dotProduct_self_nonneg' _
  have hbx : b ≤ x ⬝ᵥ x := by
    rcases hb0.lt_or_eq with hpos | hz
    · have h1 : b * b ≤ b * (x ⬝ᵥ x) := by
        calc b * b = ((W *ᵥ v) ⬝ᵥ x) ^ 2 := by rw [← hb1]; ring
          _ ≤ b * (x ⬝ᵥ x) := dotProduct_sq_le _ _
      exact le_of_mul_le_mul_left h1 hpos
    · rw [← hz]; exact dotProduct_self_nonneg' _
  have hσv := sigmaMin_sq_le W hk v
  apply sq_le_lpNorm (lpNorm_two_nonneg _)
  rw [mul_pow, lpNorm_two_sq, lpNorm_two_sq, sqrt_pinv_dot W hW, pinv_quad W hW, ← hv]
  nlinarith

/-- The bound is attained at `x = W v₀`, `v₀` the bottom eigenvector of `WᵀW`. -/
lemma exists_lpNorm_sqrt_pinv_eq (hk : 1 ≤ k) (hW : W.rank = k) :
    ∃ x : Fin d → ℝ, x ≠ 0 ∧
      lpNorm 2 (cfc Real.sqrt (pinv (W * Wᵀ)) *ᵥ x) * sigmaMin W = lpNorm 2 x := by
  have hσ := sigmaMin_pos W hk hW
  obtain ⟨v₀, hv0, hv⟩ := exists_sigmaMin_eigvec W hk
  have hpos : 0 < v₀ ⬝ᵥ v₀ := by
    rcases (dotProduct_self_nonneg' v₀).lt_or_eq with h | h
    · exact h
    · exact absurd (dotProduct_self_eq_zero.mp h.symm) hv0
  have hxx : (W *ᵥ v₀) ⬝ᵥ (W *ᵥ v₀) = sigmaMin W ^ 2 * (v₀ ⬝ᵥ v₀) := by
    rw [← dot_gram, hv, dotProduct_smul, smul_eq_mul]
  refine ⟨W *ᵥ v₀, ?_, ?_⟩
  · intro h
    rw [h, dotProduct_zero] at hxx
    have : 0 < sigmaMin W ^ 2 * (v₀ ⬝ᵥ v₀) := mul_pos (pow_pos hσ 2) hpos
    linarith
  · apply (sq_eq_sq₀ (mul_nonneg (lpNorm_two_nonneg _) hσ.le) (lpNorm_two_nonneg _)).mp
    rw [mul_pow, lpNorm_two_sq, lpNorm_two_sq, sqrt_pinv_dot W hW, pinv_quad W hW, hxx]
    have e : (Wᵀ * W)⁻¹ *ᵥ (Wᵀ *ᵥ (W *ᵥ v₀)) = v₀ := by
      have := inv_gram_mulVec W hW v₀
      rw [← Matrix.mulVec_mulVec] at this
      exact this
    rw [e]; ring

end sqrtPinv

end P2mLib.Latent

end Solutions_Lib_LatentLinAlg

open LatentRobust P2mLib.Latent Matrix in
theorem solution {d k : ℕ} (W : Matrix (Fin d) (Fin k) ℝ) (hk : 1 ≤ k)
    (hW : W.rank = k) :
    ‖LinearMap.toContinuousLinearMap
        (Matrix.toEuclideanLin (cfc Real.sqrt (pinv (W * W.transpose))))‖ =
      1 / sigmaMin W := by
  have hσ := sigmaMin_pos W hk hW
  set R := cfc Real.sqrt (pinv (W * W.transpose))
  have happ : ∀ x : EuclideanSpace ℝ (Fin d),
      ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin R) x‖ = lpNorm 2 (R *ᵥ x.ofLp) := by
    intro x
    rw [← norm_toLp_eq_lpNorm]
    simp only [LinearMap.coe_toContinuousLinearMap']
    rw [toLpLin_apply 2 2]
  have hnorm : ∀ x : EuclideanSpace ℝ (Fin d), lpNorm 2 x.ofLp = ‖x‖ := by
    intro x
    rw [← norm_toLp_eq_lpNorm]
  apply le_antisymm
  · apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro x
    rw [happ]
    calc lpNorm 2 (R *ᵥ x.ofLp) ≤ lpNorm 2 x.ofLp / sigmaMin W :=
          lpNorm_sqrt_pinv_le W hk hW _
      _ = 1 / sigmaMin W * ‖x‖ := by rw [hnorm]; ring
  · obtain ⟨x₀, hx0, h⟩ := exists_lpNorm_sqrt_pinv_eq W hk hW
    set x : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 x₀
    have hxn : 0 < ‖x‖ := by
      have : x ≠ 0 := fun h' => hx0 (by simpa [x] using congrArg WithLp.ofLp h')
      exact norm_pos_iff.mpr this
    have h1 := ContinuousLinearMap.le_opNorm
      (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin R)) x
    rw [happ, show x.ofLp = x₀ from rfl] at h1
    have h2 : lpNorm 2 x₀ = ‖x‖ := by rw [← hnorm]
    have h3 : lpNorm 2 (R *ᵥ x₀) = ‖x‖ / sigmaMin W := by
      rw [eq_div_iff hσ.ne', h, h2]
    rw [h3] at h1
    refine le_of_mul_le_mul_right ?_ hxn
    calc 1 / sigmaMin W * ‖x‖ = ‖x‖ / sigmaMin W := by ring
      _ ≤ _ := h1
