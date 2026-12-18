-- Prove2me | solution 1 for NLTMGauged.lemma_9
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T22:18:10.570108+00:00
-- url     : https://prove2.me/submissions/78ecfd96-3532-42af-a2c8-08f43bc84b98

import Mathlib
import Definitions.hex_4f.hex_67.Def_NLTMGauged_Qudit

open Matrix
open scoped ComplexOrder

namespace NLTMGauged.Aux9

open NLTMGauged

/-- The pre-inner product induced by a positive semidefinite matrix. -/
noncomputable def psdCore {n : Type} [Fintype n] (M : Matrix n n ℂ) (hM : M.PosSemidef) :
    PreInnerProductSpace.Core ℂ (n → ℂ) where
  inner x y := (M *ᵥ y) ⬝ᵥ star x
  conj_inner_symm x y := by
    rw [dotProduct_comm, star_dotProduct, starRingEnd_apply, star_star,
      star_mulVec, dotProduct_comm (M *ᵥ y), dotProduct_mulVec, hM.isHermitian.eq]
  re_inner_nonneg x := dotProduct_comm _ (star x) ▸ hM.re_dotProduct_nonneg x
  add_left := by simp only [star_add, dotProduct_add, forall_const]
  smul_left _ _ _ := by rw [← smul_eq_mul, ← dotProduct_smul, starRingEnd_apply, ← star_smul]

/-- Cauchy–Schwarz for a positive semidefinite matrix. -/
theorem cs_psd {n : Type} [Fintype n] (M : Matrix n n ℂ) (hM : M.PosSemidef) (v w : n → ℂ) :
    ‖star v ⬝ᵥ (M *ᵥ w)‖ ^ 2 ≤ (star v ⬝ᵥ (M *ᵥ v)).re * (star w ⬝ᵥ (M *ᵥ w)).re := by
  have h := @InnerProductSpace.Core.inner_mul_inner_self_le ℂ (n → ℂ) _ _ _ (psdCore M hM) v w
  have hsym := (psdCore M hM).conj_inner_symm w v
  change ‖(M *ᵥ w) ⬝ᵥ star v‖ * ‖(M *ᵥ v) ⬝ᵥ star w‖ ≤
    RCLike.re ((M *ᵥ v) ⬝ᵥ star v) * RCLike.re ((M *ᵥ w) ⬝ᵥ star w) at h
  change (starRingEnd ℂ) ((M *ᵥ w) ⬝ᵥ star v) = (M *ᵥ v) ⬝ᵥ star w at hsym
  rw [← hsym, Complex.norm_conj, dotProduct_comm (M *ᵥ w), dotProduct_comm (M *ᵥ v),
    dotProduct_comm (M *ᵥ w)] at h
  rw [sq]
  exact h

theorem re_dot_self {n : Type} [Fintype n] (v : n → ℂ) :
    (star v ⬝ᵥ v).re = ∑ i, ‖v i‖ ^ 2 := by
  simp only [dotProduct, Pi.star_apply, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]

theorem re_dot_self_nonneg {n : Type} [Fintype n] (v : n → ℂ) : 0 ≤ (star v ⬝ᵥ v).re := by
  rw [re_dot_self]; positivity

theorem dot_self_eq_zero {n : Type} [Fintype n] (v : n → ℂ) (h : (star v ⬝ᵥ v).re = 0) :
    v = 0 := by
  rw [re_dot_self] at h
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => by positivity)).mp h
  funext i
  have hi := this i (Finset.mem_univ i)
  simpa using hi

/-- The quadratic form is controlled by the operator norm. -/
theorem quad_le_opNorm {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) (y : n → ℂ) :
    ‖star y ⬝ᵥ (A *ᵥ y)‖ ≤ opNorm A * (star y ⬝ᵥ y).re := by
  set Y : EuclideanSpace ℂ n := WithLp.toLp 2 y with hY
  have h1 : star y ⬝ᵥ (A *ᵥ y) = inner ℂ Y (Matrix.toEuclideanCLM (𝕜 := ℂ) A Y) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    rfl
  have h2 : (star y ⬝ᵥ y).re = ‖Y‖ ^ 2 := by
    rw [re_dot_self, EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
  rw [h1, h2]
  calc ‖inner ℂ Y (Matrix.toEuclideanCLM (𝕜 := ℂ) A Y)‖
      ≤ ‖Y‖ * ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A Y‖ := norm_inner_le_norm _ _
    _ ≤ ‖Y‖ * (‖Matrix.toEuclideanCLM (𝕜 := ℂ) A‖ * ‖Y‖) :=
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
    _ = opNorm A * ‖Y‖ ^ 2 := by unfold opNorm; ring

/-- Two subspaces meeting trivially have dimensions adding to at most the ambient dimension. -/
theorem finrank_add_le_of_inf {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (A C : Submodule ℂ V) (h : ∀ x ∈ A, x ∈ C → x = 0) :
    Module.finrank ℂ A + Module.finrank ℂ C ≤ Module.finrank ℂ V := by
  have hinf : A ⊓ C = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    rw [Submodule.mem_bot]
    exact h x (Submodule.mem_inf.mp hx).1 (Submodule.mem_inf.mp hx).2
  have := Submodule.finrank_sup_add_finrank_inf_eq A C
  rw [hinf, finrank_bot, add_zero] at this
  rw [← this]
  exact Submodule.finrank_le _

/-- A dot-orthonormal family is linearly independent. -/
theorem linIndep_of_orthonormal {n J : Type} [Fintype n] [Fintype J] [DecidableEq J]
    (v : J → n → ℂ) (hv : ∀ j j', star (v j) ⬝ᵥ v j' = if j = j' then 1 else 0) :
    LinearIndependent ℂ v := by
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  have := congrArg (fun w => star (v j) ⬝ᵥ w) hc
  simp only [dotProduct_sum, dotProduct_smul, hv, smul_eq_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, if_true, dotProduct_zero] at this
  exact this

/-- Quadratic forms of a combination of a dot-orthonormal eigenfamily. -/
theorem quad_expand {n J : Type} [Fintype n] [Fintype J] [DecidableEq J] (M : Matrix n n ℂ)
    (v : J → n → ℂ) (hv : ∀ j j', star (v j) ⬝ᵥ v j' = if j = j' then 1 else 0)
    (μ : J → ℝ) (hM : ∀ j, M *ᵥ v j = (μ j : ℂ) • v j) (c : J → ℂ) :
    star (∑ j, c j • v j) ⬝ᵥ (M *ᵥ ∑ j, c j • v j) =
        ∑ j, (μ j : ℂ) * (star (c j) * c j) ∧
      star (∑ j, c j • v j) ⬝ᵥ (∑ j, c j • v j) = ∑ j, star (c j) * c j := by
  have hMx : M *ᵥ ∑ j, c j • v j = ∑ j, (c j * μ j) • v j := by
    rw [Matrix.mulVec_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [Matrix.mulVec_smul, hM j, smul_smul]
  have hstar : star (∑ j, c j • v j) = ∑ j, star (c j) • star (v j) := by
    rw [star_sum]
    simp only [star_smul]
  constructor
  · rw [hMx, hstar, sum_dotProduct]
    apply Finset.sum_congr rfl
    intro j _
    rw [smul_dotProduct, dotProduct_sum]
    simp only [dotProduct_smul, hv, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, if_true]
    ring
  · rw [hstar, sum_dotProduct]
    apply Finset.sum_congr rfl
    intro j _
    rw [smul_dotProduct, dotProduct_sum]
    simp only [dotProduct_smul, hv, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, if_true]

/-- On the span of eigenvectors with eigenvalues `> a` the form exceeds `a`. -/
theorem quad_gt {n J : Type} [Fintype n] [Fintype J] [DecidableEq J] (M : Matrix n n ℂ)
    (v : J → n → ℂ) (hv : ∀ j j', star (v j) ⬝ᵥ v j' = if j = j' then 1 else 0)
    (μ : J → ℝ) (hM : ∀ j, M *ᵥ v j = (μ j : ℂ) • v j) (a : ℝ) (hμ : ∀ j, a < μ j)
    (x : n → ℂ) (hx : x ∈ Submodule.span ℂ (Set.range v)) (hx0 : x ≠ 0) :
    a * (star x ⬝ᵥ x).re < (star x ⬝ᵥ (M *ᵥ x)).re := by
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hx
  obtain ⟨h1, h2⟩ := quad_expand M v hv μ hM c
  rw [h1, h2]
  have hc : ∃ j, c j ≠ 0 := by
    by_contra hall
    push_neg at hall
    apply hx0
    simp [hall]
  obtain ⟨j0, hj0⟩ := hc
  have e : ∀ j, star (c j) * c j = ((Complex.normSq (c j) : ℝ) : ℂ) := by
    intro j
    rw [Complex.star_def, mul_comm, Complex.mul_conj]
  simp only [e, Complex.re_sum, ← Complex.ofReal_mul, Complex.ofReal_re, Finset.mul_sum]
  apply Finset.sum_lt_sum
  · intro j _
    exact mul_le_mul_of_nonneg_right (hμ j).le (Complex.normSq_nonneg _)
  · exact ⟨j0, Finset.mem_univ _, mul_lt_mul_of_pos_right (hμ j0) (Complex.normSq_pos.mpr hj0)⟩

/-- On the span of eigenvectors with eigenvalues `≤ a` the form is at most `a`. -/
theorem quad_le {n J : Type} [Fintype n] [Fintype J] [DecidableEq J] (M : Matrix n n ℂ)
    (v : J → n → ℂ) (hv : ∀ j j', star (v j) ⬝ᵥ v j' = if j = j' then 1 else 0)
    (μ : J → ℝ) (hM : ∀ j, M *ᵥ v j = (μ j : ℂ) • v j) (a : ℝ) (hμ : ∀ j, μ j ≤ a)
    (x : n → ℂ) (hx : x ∈ Submodule.span ℂ (Set.range v)) :
    (star x ⬝ᵥ (M *ᵥ x)).re ≤ a * (star x ⬝ᵥ x).re := by
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hx
  obtain ⟨h1, h2⟩ := quad_expand M v hv μ hM c
  rw [h1, h2]
  have e : ∀ j, star (c j) * c j = ((Complex.normSq (c j) : ℝ) : ℂ) := by
    intro j
    rw [Complex.star_def, mul_comm, Complex.mul_conj]
  simp only [e, Complex.re_sum, ← Complex.ofReal_mul, Complex.ofReal_re, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  exact mul_le_mul_of_nonneg_right (hμ j) (Complex.normSq_nonneg _)

section KronEig

variable {K g : ℕ} {B : Matrix (Fin g) (Fin g) ℂ}

/-- The eigenvectors `e_k ⊗ b_i` of `I_K ⊗ B`. -/
noncomputable def kv (hB : B.IsHermitian) (j : Fin K × Fin g) : Fin K × Fin g → ℂ :=
  fun p => if p.1 = j.1 then (hB.eigenvectorBasis j.2).ofLp p.2 else 0

theorem kv_orth (hB : B.IsHermitian) (j j' : Fin K × Fin g) :
    star (kv hB j) ⬝ᵥ kv hB j' = if j = j' then 1 else 0 := by
  have hb := (orthonormal_iff_ite.mp hB.eigenvectorBasis.orthonormal) j.2 j'.2
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at hb
  have key : star (kv hB j) ⬝ᵥ kv hB j' = (if j.1 = j'.1 then 1 else 0) *
      (star (hB.eigenvectorBasis j.2).ofLp ⬝ᵥ (hB.eigenvectorBasis j'.2).ofLp) := by
    simp only [dotProduct, kv, Pi.star_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single j.1]
    · by_cases h1 : j.1 = j'.1
      · simp [h1]
      · simp [h1, Ne.symm h1]
    · intro k _ hk
      simp [hk]
    · intro h
      exact absurd (Finset.mem_univ _) h
  rw [key, hb]
  by_cases h1 : j.1 = j'.1 <;> by_cases h2 : j.2 = j'.2 <;> simp [h1, h2, Prod.ext_iff]

theorem kv_eig (hB : B.IsHermitian) (j : Fin K × Fin g) :
    (Matrix.kronecker (1 : Matrix (Fin K) (Fin K) ℂ) B) *ᵥ kv hB j =
      ((hB.eigenvalues j.2 : ℝ) : ℂ) • kv hB j := by
  have hbB := hB.mulVec_eigenvectorBasis j.2
  funext p
  obtain ⟨k, l⟩ := p
  have hl := congrFun hbB l
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply] at hl
  have e : ∀ x x1, (Matrix.kronecker (1 : Matrix (Fin K) (Fin K) ℂ) B) (k, l) (x, x1) =
      (1 : Matrix (Fin K) (Fin K) ℂ) k x * B l x1 := fun x x1 => Matrix.kronecker_apply _ _ _ _ _ _
  change ∑ p : Fin K × Fin g, Matrix.kronecker (1 : Matrix (Fin K) (Fin K) ℂ) B (k, l) p *
      kv hB j p = ((hB.eigenvalues j.2 : ℝ) : ℂ) * kv hB j (k, l)
  rw [Fintype.sum_prod_type]
  simp only [e, Matrix.one_apply, kv]
  by_cases hk : k = j.1
  · subst hk
    rw [Finset.sum_eq_single j.1]
    · simp only [if_true, one_mul]
      rw [hl, Complex.real_smul]
    · intro x _ hx
      simp [Ne.symm hx]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · simp [hk]

end KronEig

theorem dot_adj {m n : Type} [Fintype m] [Fintype n] (A : Matrix m n ℂ) (u : n → ℂ)
    (v : m → ℂ) : star (A *ᵥ u) ⬝ᵥ v = star u ⬝ᵥ (Aᴴ *ᵥ v) := by
  rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec]

theorem mat_ext_mulVec {m n : Type} [Fintype n] [DecidableEq n] (A B : Matrix m n ℂ)
    (h : ∀ v, A *ᵥ v = B *ᵥ v) : A = B := by
  ext i j
  have := congrFun (h (Pi.single j 1)) i
  simpa [Matrix.mulVec_single] using this

theorem main9 {ι : Type} [Fintype ι] [DecidableEq ι] (P Q F : Matrix ι ι ℂ)
    (hP : IsOrthProj P) (hQ : IsOrthProj Q)
    (a : ℝ) (ha0 : 0 < a) (ha : a < 1 / 2) (hFP : opNorm (F - P) ≤ a)
    (K g : ℕ) (hdiv : ¬ K ∣ P.rank)
    (B : Matrix (Fin g) (Fin g) ℂ) (hB : B.IsHermitian)
    (U : Matrix ι (Fin K × Fin g) ℂ) (hU : Uᴴ * U = 1) (hUr : matRange U = matRange Q)
    (hcomp : Uᴴ * (Q * F * Q) * U = Matrix.kronecker (1 : Matrix (Fin K) (Fin K) ℂ) B) :
    1 - 2 * a ≤ opNorm (P * (1 - Q) * P) := by
  by_contra hcon
  push_neg at hcon
  set M := Matrix.kronecker (1 : Matrix (Fin K) (Fin K) ℂ) B with hM
  have hPP : P * P = P := hP.1
  have hPh : Pᴴ = P := hP.2.eq
  have hQQ : Q * Q = Q := hQ.1
  have hQh : Qᴴ = Q := hQ.2.eq
  -- `QU = U`, `UUᴴQ = Q`
  have hQU : Q * U = U := by
    apply mat_ext_mulVec
    intro w
    have hw : U *ᵥ w ∈ matRange Q := by
      rw [← hUr]
      exact ⟨w, by rw [Matrix.toLin'_apply]⟩
    obtain ⟨y, hy⟩ := hw
    rw [Matrix.toLin'_apply] at hy
    rw [← Matrix.mulVec_mulVec, ← hy, Matrix.mulVec_mulVec, hQQ]
  have hUUQ : U * Uᴴ * Q = Q := by
    apply mat_ext_mulVec
    intro y
    have hy : Q *ᵥ y ∈ matRange U := by
      rw [hUr]
      exact ⟨y, by rw [Matrix.toLin'_apply]⟩
    obtain ⟨w, hw⟩ := hy
    rw [Matrix.toLin'_apply] at hw
    rw [← Matrix.mulVec_mulVec, ← hw, Matrix.mulVec_mulVec, Matrix.mul_assoc, hU, Matrix.mul_one]
  have hUQ : Uᴴ * Q = Uᴴ := by
    have := congrArg Matrix.conjTranspose hQU
    rwa [Matrix.conjTranspose_mul, hQh] at this
  have hMF : M = Uᴴ * F * U := by
    rw [← hcomp]
    calc Uᴴ * (Q * F * Q) * U = (Uᴴ * Q) * F * (Q * U) := by simp only [Matrix.mul_assoc]
      _ = Uᴴ * F * U := by rw [hUQ, hQU]
  have hUUh : (U * Uᴴ)ᴴ = U * Uᴴ := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  -- quadratic forms transported by `Uᴴ`
  have hz1 : ∀ x : ι → ℂ, star (Uᴴ *ᵥ (Q *ᵥ x)) ⬝ᵥ (Uᴴ *ᵥ (Q *ᵥ x)) =
      star (Q *ᵥ x) ⬝ᵥ (Q *ᵥ x) := by
    intro x
    rw [dot_adj, Matrix.conjTranspose_conjTranspose, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      hUUQ]
  have hz2 : ∀ x : ι → ℂ, star (Uᴴ *ᵥ (Q *ᵥ x)) ⬝ᵥ (M *ᵥ (Uᴴ *ᵥ (Q *ᵥ x))) =
      star (Q *ᵥ x) ⬝ᵥ (F *ᵥ (Q *ᵥ x)) := by
    intro x
    obtain ⟨y, hy⟩ : ∃ y, y = Q *ᵥ x := ⟨_, rfl⟩
    have hUUy : (U * Uᴴ) *ᵥ y = y := by rw [hy, Matrix.mulVec_mulVec, hUUQ]
    rw [← hy]
    have h1 : M *ᵥ (Uᴴ *ᵥ y) = Uᴴ *ᵥ (F *ᵥ y) := by
      rw [hMF, Matrix.mulVec_mulVec, show Uᴴ * F * U * Uᴴ = (Uᴴ * F) * (U * Uᴴ) by
        simp only [Matrix.mul_assoc], ← Matrix.mulVec_mulVec, hUUy, ← Matrix.mulVec_mulVec]
    calc star (Uᴴ *ᵥ y) ⬝ᵥ (M *ᵥ (Uᴴ *ᵥ y)) = star (Uᴴ *ᵥ y) ⬝ᵥ (Uᴴ *ᵥ (F *ᵥ y)) := by rw [h1]
      _ = star y ⬝ᵥ ((U * Uᴴ) *ᵥ (F *ᵥ y)) := by
          rw [dot_adj Uᴴ y, Matrix.conjTranspose_conjTranspose, Matrix.mulVec_mulVec]
      _ = star ((U * Uᴴ)ᴴ *ᵥ y) ⬝ᵥ (F *ᵥ y) := by
          rw [dot_adj (U * Uᴴ)ᴴ y, Matrix.conjTranspose_conjTranspose]
      _ = star y ⬝ᵥ (F *ᵥ y) := by rw [hUUh, hUUy]
  -- Steps A/B: on the range of `P`, `Q` keeps more than `2a` of the norm and `F` exceeds `a`
  have hPdotG : ∀ x z : ι → ℂ, P *ᵥ x = x → star x ⬝ᵥ (P *ᵥ z) = star x ⬝ᵥ z := by
    intro x z hPx
    rw [← hPh, ← dot_adj, hPx]
  have hPyG : ∀ v : ι → ℂ, star v ⬝ᵥ (P *ᵥ v) = star (P *ᵥ v) ⬝ᵥ (P *ᵥ v) := by
    intro v
    rw [dot_adj P v (P *ᵥ v), hPh, Matrix.mulVec_mulVec, hPP]
  have hRB : ∀ x ∈ LinearMap.range P.mulVecLin, x ≠ 0 →
      0 < (star (Q *ᵥ x) ⬝ᵥ (Q *ᵥ x)).re ∧
        a * (star (Q *ᵥ x) ⬝ᵥ (Q *ᵥ x)).re < (star (Q *ᵥ x) ⬝ᵥ (F *ᵥ (Q *ᵥ x))).re := by
    intro x hx hx0
    have hPx : P *ᵥ x = x := by
      obtain ⟨y0, rfl⟩ := hx
      rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hPP]
    have hPdot : ∀ z, star x ⬝ᵥ (P *ᵥ z) = star x ⬝ᵥ z := fun z => hPdotG x z hPx
    have hn2pos : 0 < (star x ⬝ᵥ x).re := by
      rcases (re_dot_self_nonneg x).lt_or_eq with h | h
      · exact h
      · exact absurd (dot_self_eq_zero x h.symm) hx0
    have hQdot : star (Q *ᵥ x) ⬝ᵥ (Q *ᵥ x) = star x ⬝ᵥ (Q *ᵥ x) := by
      rw [dot_adj Q x (Q *ᵥ x), hQh, Matrix.mulVec_mulVec, hQQ]
    have hleak : (star x ⬝ᵥ x).re - (star (Q *ᵥ x) ⬝ᵥ (Q *ᵥ x)).re <
        (1 - 2 * a) * (star x ⬝ᵥ x).re := by
      have h1 := quad_le_opNorm (P * (1 - Q) * P) x
      have h2 : (P * (1 - Q) * P) *ᵥ x = x - P *ᵥ (Q *ᵥ x) := by
        rw [← Matrix.mulVec_mulVec, hPx, ← Matrix.mulVec_mulVec, Matrix.sub_mulVec,
          Matrix.one_mulVec, Matrix.mulVec_sub, hPx]
      rw [h2, dotProduct_sub, hPdot, ← hQdot] at h1
      have h3 : (star x ⬝ᵥ x - star (Q *ᵥ x) ⬝ᵥ (Q *ᵥ x)).re ≤
          ‖star x ⬝ᵥ x - star (Q *ᵥ x) ⬝ᵥ (Q *ᵥ x)‖ := Complex.re_le_norm _
      rw [Complex.sub_re] at h3
      have h4 : opNorm (P * (1 - Q) * P) * (star x ⬝ᵥ x).re < (1 - 2 * a) * (star x ⬝ᵥ x).re :=
        mul_lt_mul_of_pos_right hcon hn2pos
      linarith
    obtain ⟨y, hy⟩ : ∃ y, y = Q *ᵥ x := ⟨_, rfl⟩
    rw [← hy] at hQdot hleak ⊢
    set n2 := (star x ⬝ᵥ x).re with hn2
    set t := (star y ⬝ᵥ y).re with ht
    have htpos : 2 * a * n2 < t := by linarith
    have ht0 : 0 < t := lt_trans (by positivity) htpos
    refine ⟨ht0, ?_⟩
    have hR : t ^ 2 ≤ n2 * (star (P *ᵥ y) ⬝ᵥ (P *ᵥ y)).re := by
      have hcs := cs_psd (1 : Matrix ι ι ℂ) Matrix.PosSemidef.one x (P *ᵥ y)
      simp only [Matrix.one_mulVec] at hcs
      rw [hPdot, ← hQdot] at hcs
      have h1 : t ≤ ‖star y ⬝ᵥ y‖ := Complex.re_le_norm _
      calc t ^ 2 ≤ ‖star y ⬝ᵥ y‖ ^ 2 := pow_le_pow_left₀ ht0.le h1 2
        _ ≤ _ := hcs
    have hFy : (star y ⬝ᵥ (F *ᵥ y)).re = (star y ⬝ᵥ (P *ᵥ y)).re +
        (star y ⬝ᵥ ((F - P) *ᵥ y)).re := by
      rw [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re]
      ring
    have hFP' : -(a * t) ≤ (star y ⬝ᵥ ((F - P) *ᵥ y)).re := by
      have h1 := quad_le_opNorm (F - P) y
      have h2 : -(star y ⬝ᵥ ((F - P) *ᵥ y)).re ≤ ‖star y ⬝ᵥ ((F - P) *ᵥ y)‖ := by
        rw [← Complex.neg_re]
        exact (Complex.re_le_norm _).trans (by rw [norm_neg])
      have h3 : opNorm (F - P) * t ≤ a * t := mul_le_mul_of_nonneg_right hFP ht0.le
      rw [← ht] at h1
      linarith
    rw [hFy, hPyG]
    set R := (star (P *ᵥ y) ⬝ᵥ (P *ᵥ y)).re with hRdef
    have hR2 : 2 * a * t < R := by
      by_contra hle
      push_neg at hle
      have : n2 * R ≤ n2 * (2 * a * t) := mul_le_mul_of_nonneg_left hle hn2pos.le
      nlinarith
    linarith
  -- Step D: `rank P ≤ #{eigenvalues of B ⊗ 1 above a}`
  set Rp := LinearMap.range P.mulVecLin with hRp
  set f : Rp →ₗ[ℂ] (Fin K × Fin g → ℂ) := (Uᴴ * Q).mulVecLin ∘ₗ Rp.subtype with hf
  have hfinj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro x hx
    rw [LinearMap.mem_ker] at hx
    rw [Submodule.mem_bot]
    by_contra hx0
    have hx0' : (x : ι → ℂ) ≠ 0 := fun h => hx0 (Subtype.ext h)
    obtain ⟨hpos, _⟩ := hRB x x.2 hx0'
    have hz : Uᴴ *ᵥ (Q *ᵥ (x : ι → ℂ)) = 0 := by
      have : f x = (Uᴴ * Q) *ᵥ (x : ι → ℂ) := rfl
      rw [Matrix.mulVec_mulVec, ← this, hx]
    have := hz1 x
    rw [hz, star_zero, zero_dotProduct] at this
    rw [← this] at hpos
    simp at hpos
  have horthK : ∀ j j' : Fin K × Fin g, star (kv hB j) ⬝ᵥ kv hB j' = if j = j' then 1 else 0 :=
    kv_orth hB
  set Cs := Submodule.span ℂ (Set.range (fun j : {j : Fin K × Fin g // ¬ a < hB.eigenvalues j.2} =>
    kv hB j.1)) with hCs
  set Ws := Submodule.span ℂ (Set.range (fun j : {j : Fin K × Fin g // a < hB.eigenvalues j.2} =>
    kv hB j.1)) with hWs
  have hli := linIndep_of_orthonormal (kv hB) horthK
  have hCdim : Module.finrank ℂ Cs = Fintype.card {j : Fin K × Fin g // ¬ a < hB.eigenvalues j.2} :=
    finrank_span_eq_card (hli.comp Subtype.val Subtype.val_injective)
  have hWdim : Module.finrank ℂ Ws = Fintype.card {j : Fin K × Fin g // a < hB.eigenvalues j.2} :=
    finrank_span_eq_card (hli.comp Subtype.val Subtype.val_injective)
  have hsubC : ∀ j j' : {j : Fin K × Fin g // ¬ a < hB.eigenvalues j.2},
      star (kv hB j.1) ⬝ᵥ kv hB j'.1 = if j = j' then 1 else 0 := by
    intro j j'
    rw [horthK]
    simp only [Subtype.ext_iff]
  have hsubW : ∀ j j' : {j : Fin K × Fin g // a < hB.eigenvalues j.2},
      star (kv hB j.1) ⬝ᵥ kv hB j'.1 = if j = j' then 1 else 0 := by
    intro j j'
    rw [horthK]
    simp only [Subtype.ext_iff]
  have hD : P.rank + Fintype.card {j : Fin K × Fin g // ¬ a < hB.eigenvalues j.2} ≤ K * g := by
    have h1 := finrank_add_le_of_inf (LinearMap.range f) Cs (by
      intro z hz hzC
      obtain ⟨x, rfl⟩ := hz
      by_contra hne
      have hx0 : (x : ι → ℂ) ≠ 0 := by
        intro h
        apply hne
        have : x = 0 := Subtype.ext h
        rw [this, map_zero]
      obtain ⟨_, hgt⟩ := hRB x x.2 hx0
      have hfx : f x = Uᴴ *ᵥ (Q *ᵥ (x : ι → ℂ)) := by
        show (Uᴴ * Q) *ᵥ (x : ι → ℂ) = _
        rw [Matrix.mulVec_mulVec]
      have hle := quad_le M (fun j : {j : Fin K × Fin g // ¬ a < hB.eigenvalues j.2} => kv hB j.1)
        hsubC (fun j => hB.eigenvalues j.1.2) (fun j => kv_eig hB j.1) a
        (fun j => not_lt.mp j.2) (f x) hzC
      rw [hfx, hz1, hz2] at hle
      linarith)
    rw [LinearMap.finrank_range_of_inj hfinj, hCdim] at h1
    have hrk : Module.finrank ℂ Rp = P.rank := rfl
    rw [hrk, Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin] at h1
    exact h1
  -- Step E: `#{eigenvalues above a} ≤ rank P`
  have hUinj : Function.Injective U.mulVecLin := by
    intro w w' h
    rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply] at h
    have := congrArg (fun v => Uᴴ *ᵥ v) h
    simp only [Matrix.mulVec_mulVec, hU, Matrix.one_mulVec] at this
    exact this
  have hE : Fintype.card {j : Fin K × Fin g // a < hB.eigenvalues j.2} +
      Module.finrank ℂ (LinearMap.ker P.mulVecLin) ≤ Fintype.card ι := by
    have h1 := finrank_add_le_of_inf (Ws.map U.mulVecLin) (LinearMap.ker P.mulVecLin) (by
      intro y hy hyK
      obtain ⟨w, hw, rfl⟩ := hy
      simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hyK
      rw [Matrix.mulVecLin_apply]
      by_contra hne
      have hw0 : w ≠ 0 := by
        intro h; apply hne; rw [h, Matrix.mulVec_zero]
      have hgt := quad_gt M (fun j : {j : Fin K × Fin g // a < hB.eigenvalues j.2} => kv hB j.1)
        hsubW (fun j => hB.eigenvalues j.1.2) (fun j => kv_eig hB j.1) a (fun j => j.2) w hw hw0
      have e1 : star w ⬝ᵥ (M *ᵥ w) = star (U *ᵥ w) ⬝ᵥ (F *ᵥ (U *ᵥ w)) := by
        rw [hMF, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, dot_adj]
      have e2 : star w ⬝ᵥ w = star (U *ᵥ w) ⬝ᵥ (U *ᵥ w) := by
        rw [dot_adj, Matrix.mulVec_mulVec, hU, Matrix.one_mulVec]
      set y := U *ᵥ w with hy
      have hFy : (star y ⬝ᵥ (F *ᵥ y)).re = (star y ⬝ᵥ ((F - P) *ᵥ y)).re := by
        rw [Matrix.sub_mulVec, dotProduct_sub, hyK, dotProduct_zero, sub_zero]
      have h2 := quad_le_opNorm (F - P) y
      have h3 : (star y ⬝ᵥ ((F - P) *ᵥ y)).re ≤ ‖star y ⬝ᵥ ((F - P) *ᵥ y)‖ := Complex.re_le_norm _
      have h4 : opNorm (F - P) * (star y ⬝ᵥ y).re ≤ a * (star y ⬝ᵥ y).re :=
        mul_le_mul_of_nonneg_right hFP (re_dot_self_nonneg y)
      rw [e1, e2] at hgt
      linarith)
    rw [(Submodule.equivMapOfInjective _ hUinj Ws).finrank_eq.symm, hWdim,
      Module.finrank_fintype_fun_eq_card] at h1
    exact h1
  have hrn := LinearMap.finrank_range_add_finrank_ker P.mulVecLin
  rw [Module.finrank_fintype_fun_eq_card] at hrn
  have hrk : Module.finrank ℂ (LinearMap.range P.mulVecLin) = P.rank := rfl
  rw [hrk] at hrn
  have hcompl := Fintype.card_subtype_compl (fun j : Fin K × Fin g => a < hB.eigenvalues j.2)
  have hle := Fintype.card_subtype_le (fun j : Fin K × Fin g => a < hB.eigenvalues j.2)
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hcompl hle
  have heq : P.rank = Fintype.card {j : Fin K × Fin g // a < hB.eigenvalues j.2} := by
    have h1 : Fintype.card {j : Fin K × Fin g // ¬ a < hB.eigenvalues j.2} =
        K * g - Fintype.card {j : Fin K × Fin g // a < hB.eigenvalues j.2} := hcompl
    omega
  have hcard : Fintype.card {j : Fin K × Fin g // a < hB.eigenvalues j.2} =
      K * Fintype.card {i : Fin g // a < hB.eigenvalues i} := by
    rw [Fintype.card_subtype, Fintype.card_subtype]
    rw [show (Finset.univ.filter fun j : Fin K × Fin g => a < hB.eigenvalues j.2) =
        (Finset.univ : Finset (Fin K)) ×ˢ (Finset.univ.filter fun i => a < hB.eigenvalues i) by
      ext ⟨k, i⟩
      simp]
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
  exact hdiv ⟨_, heq.trans hcard⟩

end NLTMGauged.Aux9

open NLTMGauged

theorem solution {ι : Type} [Fintype ι] [DecidableEq ι] (P Q F : Matrix ι ι ℂ)
    (hP : IsOrthProj P) (hP0 : P ≠ 0) (hQ : IsOrthProj Q) (hF : F.IsHermitian)
    (a : ℝ) (ha0 : 0 < a) (ha : a < 1 / 2) (hFP : opNorm (F - P) ≤ a)
    (K g : ℕ) (hK : 1 ≤ K) (hdiv : ¬ K ∣ P.rank)
    (B : Matrix (Fin g) (Fin g) ℂ) (hB : B.IsHermitian)
    (U : Matrix ι (Fin K × Fin g) ℂ) (hU : Uᴴ * U = 1) (hUr : matRange U = matRange Q)
    (hcomp : Uᴴ * (Q * F * Q) * U = Matrix.kronecker (1 : Matrix (Fin K) (Fin K) ℂ) B) :
    1 - 2 * a ≤ opNorm (P * (1 - Q) * P) :=
  NLTMGauged.Aux9.main9 P Q F hP hQ a ha0 ha hFP K g hdiv B hB U hU hUr hcomp
