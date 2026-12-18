-- Prove2me | solution 1 for ShadowIncapacity.lemma_S7
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T10:34:39.404694+00:00
-- url     : https://prove2.me/submissions/18e6e4ab-e130-4896-9724-c0884d5257c5
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_01.hex_53.Def_ShadowIncapacity_Orders
import Theorems.hex_e6.hex_e6.Thm_ShadowIncapacity_lemma_S2
import Theorems.hex_8c.hex_83.Thm_ShadowIncapacity_theorem_S5

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.style.longLine false

open ShadowIncapacity
open Matrix
open scoped ComplexOrder Kronecker BigOperators

namespace S12W

/-! ## Part A: linear expansions, reindexing, relative entropy invariance -/

section A

variable {A B : Type}

/-- The linear map underlying a complex-linear `Φ`. -/
def linOf (Φ : SOp A B) (h : IsCLinear Φ) : Op A →ₗ[ℂ] Op B where
  toFun := Φ
  map_add' := h.1
  map_smul' := h.2

lemma expand [Fintype A] [DecidableEq A] {Φ : SOp A B} (h : IsCLinear Φ) (X : Op A) :
    Φ X = ∑ a, ∑ a', X a a' • Φ (Matrix.single a a' 1) := by
  have hX : X = ∑ a, ∑ a', X a a' • (Matrix.single a a' (1 : ℂ)) := by
    conv_lhs => rw [Matrix.matrix_eq_sum_single X]
    refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun a' _ => ?_))
    rw [Matrix.smul_single, smul_eq_mul, mul_one]
  have : Φ X = linOf Φ h (∑ a, ∑ a', X a a' • (Matrix.single a a' (1 : ℂ))) := by
    rw [← hX]; rfl
  rw [this, map_sum]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [map_sum]
  refine Finset.sum_congr rfl (fun a' _ => ?_)
  rw [map_smul]
  rfl

lemma expand_apply [Fintype A] [DecidableEq A] {Φ : SOp A B} (h : IsCLinear Φ) (X : Op A)
    (b b' : B) : Φ X b b' = ∑ a, ∑ a', X a a' * Φ (Matrix.single a a' 1) b b' := by
  rw [expand h X]
  simp [Matrix.sum_apply]

lemma lin_sub {Φ : SOp A B} (h : IsCLinear Φ) (X Y : Op A) : Φ (X - Y) = Φ X - Φ Y :=
  map_sub (linOf Φ h) X Y

lemma lin_smul {Φ : SOp A B} (h : IsCLinear Φ) (c : ℂ) (X : Op A) : Φ (c • X) = c • Φ X :=
  h.2 c X

variable {R R' : Type}

lemma ampR_apply [Fintype A] [DecidableEq A] {Φ : SOp A B} (h : IsCLinear Φ)
    (X : Op (R × A)) (x y : R × B) :
    ampR Φ X x y = ∑ a, ∑ a', X (x.1, a) (y.1, a') * Φ (Matrix.single a a' 1) x.2 y.2 := by
  unfold ampR
  rw [Matrix.of_apply, expand_apply h]
  rfl

lemma ampR_sub_smul {Φ : SOp A B} (h : IsCLinear Φ) (c : ℂ) (X Y : Op (R × A)) :
    ampR Φ (c • X - Y) = c • ampR Φ X - ampR Φ Y := by
  ext x y
  have : (Matrix.of fun a a' => (c • X - Y) (x.1, a) (y.1, a')) =
      c • (Matrix.of fun a a' => X (x.1, a) (y.1, a')) - Matrix.of fun a a' => Y (x.1, a) (y.1, a') := by
    ext a a'; simp
  show Φ (Matrix.of fun a a' => (c • X - Y) (x.1, a) (y.1, a')) x.2 y.2 = _
  rw [this, lin_sub h, lin_smul h]
  rfl

/-- `ampR` commutes with reindexing the reference system. -/
lemma ampR_submatrix (Φ : SOp A B) (e : R' → R) (X : Op (R × A)) :
    ampR Φ (X.submatrix (Prod.map e id) (Prod.map e id)) =
      (ampR Φ X).submatrix (Prod.map e id) (Prod.map e id) := by
  ext x y
  rfl

lemma ampR_trace [Fintype A] [Fintype B] [Fintype R] {Φ : SOp A B} (hTP : IsTP Φ)
    (X : Op (R × A)) : (ampR Φ X).trace = X.trace := by
  unfold Matrix.trace
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  have := hTP (Matrix.of fun a a' => X (x, a) (x, a'))
  unfold Matrix.trace at this
  simpa [ampR] using this

/-- Complete positivity with an arbitrary finite reference system. -/
lemma cp_gen [Fintype A] [Fintype B] {Φ : SOp A B} (hCP : IsCP Φ) (R : Type) [Fintype R]
    (X : Op (R × A)) (hX : X.PosSemidef) : (ampR Φ X).PosSemidef := by
  classical
  let e := Fintype.equivFin R
  have h1 := hCP (Fintype.card R) (X.submatrix (Prod.map e.symm id) (Prod.map e.symm id))
    (hX.submatrix _)
  rw [ampR_submatrix] at h1
  have h2 := h1.submatrix (Prod.map e id)
  rw [Matrix.submatrix_submatrix] at h2
  have he : (Prod.map e.symm id ∘ Prod.map e id : R × B → R × B) = id := by
    funext p
    rcases p with ⟨r, b⟩
    simp only [Function.comp_apply, Prod.map_apply, Equiv.symm_apply_apply, id_eq]
  rw [he, Matrix.submatrix_id_id] at h2
  exact h2

/-! ### Reindexing by an equivalence -/

variable {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

lemma trace_sub_equiv (e : n ≃ m) (X : Op m) : (X.submatrix e e).trace = X.trace := by
  unfold Matrix.trace
  exact Equiv.sum_comp e (fun i => X i i)

lemma mulVec_sub_equiv (e : n ≃ m) (X : Op m) (w : m → ℂ) :
    (X.submatrix e e) *ᵥ (w ∘ e) = (X *ᵥ w) ∘ e := by
  funext i
  simp only [Matrix.mulVec, dotProduct, Function.comp_apply, Matrix.submatrix_apply]
  exact Equiv.sum_comp e (fun j => X (e i) j * w j)

lemma suppLE_sub (e : n ≃ m) {ρ σ : Op m} (h : SuppLE ρ σ) :
    SuppLE (ρ.submatrix e e) (σ.submatrix e e) := by
  intro y hy
  obtain ⟨v, rfl⟩ := hy
  have hv : (ρ.submatrix e e) *ᵥ v = (ρ *ᵥ (v ∘ e.symm)) ∘ e := by
    rw [← mulVec_sub_equiv]
    congr 1
    funext i; simp
  obtain ⟨w, hw⟩ := h ⟨v ∘ e.symm, rfl⟩
  refine ⟨w ∘ e, ?_⟩
  change (σ.submatrix e e) *ᵥ (w ∘ e) = (ρ.submatrix e e) *ᵥ v
  rw [mulVec_sub_equiv, hv]
  change (σ.mulVecLin w) ∘ e = _
  rw [hw]
  rfl

lemma sub_sub_symm (e : n ≃ m) (X : Op m) : (X.submatrix e e).submatrix e.symm e.symm = X := by
  rw [Matrix.submatrix_submatrix]
  have : (e ∘ e.symm : m → m) = id := by funext i; simp
  rw [this, Matrix.submatrix_id_id]

lemma suppLE_sub_iff (e : n ≃ m) (ρ σ : Op m) :
    SuppLE (ρ.submatrix e e) (σ.submatrix e e) ↔ SuppLE ρ σ := by
  refine ⟨fun h => ?_, suppLE_sub e⟩
  have := suppLE_sub e.symm h
  rwa [sub_sub_symm, sub_sub_symm] at this

/-- The star-algebra homomorphism `X ↦ X.submatrix e e`. -/
def subStar (e : n ≃ m) : Matrix m m ℂ →⋆ₐ[ℂ] Matrix n n ℂ :=
  { (Matrix.reindexAlgEquiv ℂ ℂ e.symm).toAlgHom with
    map_star' := fun X => by
      simp [Matrix.coe_reindexAlgEquiv, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_submatrix] }

lemma subStar_apply (e : n ≃ m) (X : Op m) : subStar e X = X.submatrix e e := rfl

lemma hermFun_eq_cfc (f : ℝ → ℝ) (X : Op m) (hX : X.IsHermitian) : hermFun f X = cfc f X := by
  rw [hX.cfc_eq, IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
  unfold hermFun
  rw [dif_pos hX]
  rfl

lemma hermFun_sub (f : ℝ → ℝ) (e : n ≃ m) (X : Op m) (hX : X.IsHermitian) :
    hermFun f (X.submatrix e e) = (hermFun f X).submatrix e e := by
  have hX' : (X.submatrix e e).IsHermitian := hX.submatrix e
  rw [hermFun_eq_cfc f _ hX', hermFun_eq_cfc f _ hX, ← subStar_apply, ← subStar_apply]
  refine ((subStar e).map_cfc f X ?_ ?_ ?_ ?_).symm
  · rw [continuousOn_iff_continuous_domRestrict]; fun_prop
  · have : (⇑(subStar e) : Op m → Op n) = fun Y => Y.submatrix e e := by
      funext Y; exact subStar_apply e Y
    rw [this]
    exact continuous_id.matrix_submatrix e e
  · exact hX
  · rw [subStar_apply]; exact hX'

lemma relEnt_sub (e : n ≃ m) (ρ σ : Op m) (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian) :
    relEnt (ρ.submatrix e e) (σ.submatrix e e) = relEnt ρ σ := by
  unfold relEnt
  rw [hermFun_sub _ e ρ hρ, hermFun_sub _ e σ hσ]
  have h1 : (ρ.submatrix e e * ((hermFun Real.log ρ).submatrix e e -
      (hermFun Real.log σ).submatrix e e)).trace =
      (ρ * (hermFun Real.log ρ - hermFun Real.log σ)).trace := by
    rw [Matrix.mul_sub, Matrix.mul_sub, Matrix.trace_sub, Matrix.trace_sub,
      Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, trace_sub_equiv, trace_sub_equiv]
  rw [h1]
  by_cases h : SuppLE ρ σ
  · rw [if_pos h, if_pos ((suppLE_sub_iff e ρ σ).mpr h)]
  · rw [if_neg h, if_neg (fun h' => h ((suppLE_sub_iff e ρ σ).mp h'))]

lemma isDensity_sub (e : n ≃ m) {ρ : Op m} (h : IsDensity ρ) : IsDensity (ρ.submatrix e e) :=
  ⟨h.1.submatrix e, by rw [trace_sub_equiv]; exact h.2⟩

end A


/-! ## Part B: support preservation under completely positive maps -/

section B

open scoped MatrixOrder

variable {n : Type} [Fintype n] [DecidableEq n]

lemma toLp_inj {v w : n → ℂ} (h : WithLp.toLp 2 v = WithLp.toLp 2 w) : v = w := by
  have := congrArg WithLp.ofLp h
  simpa using this

/-- `ker M ≤ ker N` implies `range Nᴴ ≤ range Mᴴ`. -/
lemma range_le_of_ker_le (M N : Matrix n n ℂ) (h : LinearMap.ker M.mulVecLin ≤ LinearMap.ker N.mulVecLin) :
    LinearMap.range Nᴴ.mulVecLin ≤ LinearMap.range Mᴴ.mulVecLin := by
  have hk : LinearMap.ker (Matrix.toEuclideanLin M) ≤ LinearMap.ker (Matrix.toEuclideanLin N) := by
    intro v hv
    rw [LinearMap.mem_ker, Matrix.toEuclideanLin_apply] at hv ⊢
    have hv' : M *ᵥ WithLp.ofLp v = 0 := by
      have := congrArg WithLp.ofLp hv
      simpa using this
    have : N *ᵥ WithLp.ofLp v = 0 := h hv'
    rw [this]
    rfl
  have h2 := Submodule.orthogonal_le hk
  rw [LinearMap.orthogonal_ker, LinearMap.orthogonal_ker,
    ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
    ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint] at h2
  rintro y ⟨v, rfl⟩
  have hy : WithLp.toLp 2 (Nᴴ *ᵥ v) ∈ LinearMap.range (Matrix.toEuclideanLin Nᴴ) :=
    ⟨WithLp.toLp 2 v, by rw [Matrix.toEuclideanLin_apply_piLp_toLp]⟩
  obtain ⟨w, hw⟩ := h2 hy
  refine ⟨WithLp.ofLp w, ?_⟩
  rw [Matrix.toEuclideanLin_apply] at hw
  exact toLp_inj hw

lemma herm_range_le {P Q : Matrix n n ℂ} (hP : P.IsHermitian) (hQ : Q.IsHermitian)
    (h : LinearMap.ker Q.mulVecLin ≤ LinearMap.ker P.mulVecLin) :
    LinearMap.range P.mulVecLin ≤ LinearMap.range Q.mulVecLin := by
  have := range_le_of_ker_le Q P h
  rwa [hP.eq, hQ.eq] at this

/-- The easy direction: for Hermitian `P`, `Q`, `range P ≤ range Q` gives `ker Q ≤ ker P`. -/
lemma ker_le_of_range_le {P Q : Matrix n n ℂ} (hP : P.IsHermitian) (hQ : Q.IsHermitian)
    (h : LinearMap.range P.mulVecLin ≤ LinearMap.range Q.mulVecLin) :
    LinearMap.ker Q.mulVecLin ≤ LinearMap.ker P.mulVecLin := by
  intro v hv
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv ⊢
  obtain ⟨w, hw⟩ := h ⟨P *ᵥ v, rfl⟩
  simp only [Matrix.mulVecLin_apply] at hw
  -- ⟨P v, P v⟩ = ⟨v, P P v⟩ = ⟨v, Q w⟩ = ⟨Q v, w⟩ = 0
  have h1 : star (P *ᵥ v) ⬝ᵥ (P *ᵥ v) = 0 := by
    have e1 : star (P *ᵥ v) ⬝ᵥ (P *ᵥ v) = star v ⬝ᵥ (P *ᵥ (P *ᵥ v)) := by
      rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, hP.eq]
    rw [e1, ← hw]
    have e2 : star v ⬝ᵥ (Q *ᵥ w) = star (Q *ᵥ v) ⬝ᵥ w := by
      rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, hQ.eq]
    rw [e2, hv, star_zero, zero_dotProduct]
  exact dotProduct_star_self_eq_zero.mp h1

lemma ker_of_dom {P Q : Matrix n n ℂ} (hP : P.PosSemidef) (c : ℝ)
    (hd : ((c : ℂ) • Q - P).PosSemidef) :
    LinearMap.ker Q.mulVecLin ≤ LinearMap.ker P.mulVecLin := by
  intro v hv
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv ⊢
  have h1 := hd.dotProduct_mulVec_nonneg v
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, hv, smul_zero, zero_sub,
    dotProduct_neg] at h1
  have h2 := hP.dotProduct_mulVec_nonneg v
  have h3 : star v ⬝ᵥ (P *ᵥ v) = 0 := le_antisymm (neg_nonneg.mp h1) h2
  exact (hP.dotProduct_mulVec_zero_iff v).mp h3

/-- Domination `P ≤ c Q` of positive semidefinite matrices gives `supp P ⊆ supp Q`. -/
lemma suppLE_of_dom {P Q : Matrix n n ℂ} (hP : P.PosSemidef) (hQ : Q.PosSemidef) (c : ℝ)
    (hd : ((c : ℂ) • Q - P).PosSemidef) : SuppLE P Q :=
  herm_range_le hP.1 hQ.1 (ker_of_dom hP c hd)

/-- A positive semidefinite `Z` is dominated by a multiple of the identity. -/
lemma psd_le_smul_one {Z : Matrix n n ℂ} (hZ : Z.PosSemidef) :
    ∃ c : ℝ, 0 ≤ c ∧ ((c : ℂ) • (1 : Matrix n n ℂ) - Z).PosSemidef := by
  set ev := hZ.1.eigenvalues
  set U : Matrix n n ℂ := (hZ.1.eigenvectorUnitary : Matrix n n ℂ)
  refine ⟨∑ i, ev i, Finset.sum_nonneg (fun i _ => hZ.eigenvalues_nonneg i), ?_⟩
  have hspec := hZ.1.spectral_theorem
  have hUU : U * star U = 1 := Unitary.mul_star_self_of_mem hZ.1.eigenvectorUnitary.2
  have heq : ((∑ i, ev i : ℝ) : ℂ) • (1 : Matrix n n ℂ) - Z =
      U * Matrix.diagonal (fun i => (((∑ j, ev j) - ev i : ℝ) : ℂ)) * Uᴴ := by
    conv_lhs => rw [hspec]
    rw [Unitary.conjStarAlgAut_apply, ← Matrix.star_eq_conjTranspose]
    have : Matrix.diagonal (fun i => (((∑ j, ev j) - ev i : ℝ) : ℂ)) =
        ((∑ i, ev i : ℝ) : ℂ) • (1 : Matrix n n ℂ) - Matrix.diagonal (RCLike.ofReal ∘ ev) := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp [Matrix.diagonal_apply_eq]
      · simp [Matrix.diagonal_apply_ne _ hij, hij]
    rw [this, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hUU]
  rw [heq]
  apply Matrix.PosSemidef.mul_mul_conjTranspose_same
  rw [Matrix.posSemidef_diagonal_iff]
  intro i
  have : ev i ≤ ∑ j, ev j :=
    Finset.single_le_sum (fun j _ => hZ.eigenvalues_nonneg j) (Finset.mem_univ i)
  exact Complex.zero_le_real.mpr (by linarith)

/-- Column-wise choice: `range B ≤ range C` gives `B = C * W`. -/
lemma exists_factor {B C : Matrix n n ℂ}
    (h : LinearMap.range B.mulVecLin ≤ LinearMap.range C.mulVecLin) : ∃ W : Matrix n n ℂ, C * W = B := by
  have hc : ∀ j, ∃ z : n → ℂ, C *ᵥ z = B *ᵥ Pi.single j 1 := by
    intro j
    obtain ⟨z, hz⟩ := h ⟨Pi.single j 1, rfl⟩
    exact ⟨z, hz⟩
  choose z hz using hc
  refine ⟨Matrix.of fun i j => z j i, ?_⟩
  ext i j
  have := congrFun (hz j) i
  simp only [Matrix.mulVec, dotProduct] at this
  rw [Matrix.mul_apply]
  simp only [Matrix.of_apply]
  rw [this]
  simp [Pi.single_apply]

/-- `supp ρ ⊆ supp σ` for positive semidefinite `ρ`, `σ` gives `ρ ≤ c σ`. -/
lemma dom_of_suppLE {ρ σ : Matrix n n ℂ} (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) (h : SuppLE ρ σ) :
    ∃ c : ℝ, 0 ≤ c ∧ ((c : ℂ) • σ - ρ).PosSemidef := by
  have hk : LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin := ker_le_of_range_le hρ.1 hσ.1 h
  obtain ⟨C, hC⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hσ.nonneg
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hρ.nonneg
  rw [Matrix.star_eq_conjTranspose] at hC hB
  have hkCB : LinearMap.ker C.mulVecLin ≤ LinearMap.ker B.mulVecLin := by
    intro v hv
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv ⊢
    have h1 : σ *ᵥ v = 0 := by rw [hC, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero]
    have h2 : ρ *ᵥ v = 0 := hk h1
    have h3 : star (B *ᵥ v) ⬝ᵥ (B *ᵥ v) = 0 := by
      have : star (B *ᵥ v) ⬝ᵥ (B *ᵥ v) = star v ⬝ᵥ (ρ *ᵥ v) := by
        rw [hB, ← Matrix.mulVec_mulVec, Matrix.star_mulVec, Matrix.dotProduct_mulVec (star v) Bᴴ]
      rw [this, h2, dotProduct_zero]
    exact dotProduct_star_self_eq_zero.mp h3
  obtain ⟨W, hW⟩ := exists_factor (range_le_of_ker_le C B hkCB)
  obtain ⟨c, hc0, hcZ⟩ := psd_le_smul_one (Matrix.posSemidef_self_mul_conjTranspose W)
  refine ⟨c, hc0, ?_⟩
  have hBW : B = Wᴴ * C := by
    have := congrArg Matrix.conjTranspose hW
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.conjTranspose_conjTranspose] at this
    exact this.symm
  have : (c : ℂ) • σ - ρ = Cᴴ * ((c : ℂ) • (1 : Matrix n n ℂ) - W * Wᴴ) * C := by
    rw [hC, hB, hBW, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
      Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]
  rw [this]
  exact hcZ.conjTranspose_mul_mul_same C

end B

/-! ## Part C: support preservation by `ampR`, general references, factorization of `tensorMap` -/

section C

variable {A B E : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype E] [DecidableEq E]

lemma suppLE_ampR {R : Type} [Fintype R] [DecidableEq R] {Φ : SOp A B} (hL : IsCLinear Φ)
    (hCP : IsCP Φ) {ρ σ : Op (R × A)} (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) (h : SuppLE ρ σ) :
    SuppLE (ampR Φ ρ) (ampR Φ σ) := by
  obtain ⟨c, _, hd⟩ := dom_of_suppLE hρ hσ h
  have h1 := cp_gen hCP R _ hd
  rw [ampR_sub_smul hL] at h1
  exact suppLE_of_dom (cp_gen hCP R ρ hρ) (cp_gen hCP R σ hσ) c h1

lemma isDensity_ampR {R : Type} [Fintype R] {Φ : SOp A B} (hΦ : IsChannel Φ) {ρ : Op (R × A)}
    (h : IsDensity ρ) : IsDensity (ampR Φ ρ) :=
  ⟨cp_gen hΦ.2.1 R ρ h.1, by rw [ampR_trace hΦ.2.2]; exact h.2⟩

lemma ampR_submatrix_equiv {R R' : Type} (Φ : SOp A B) (e : R' ≃ R) (X : Op (R × A)) :
    ampR Φ (X.submatrix (e.prodCongr (Equiv.refl A)) (e.prodCongr (Equiv.refl A))) =
      (ampR Φ X).submatrix (e.prodCongr (Equiv.refl B)) (e.prodCongr (Equiv.refl B)) := by
  ext x y
  rfl

/-- The complete less-noisy inequality for an arbitrary finite reference system. -/
lemma cre_gen {M : SOp A E} {N : SOp A B} (h : CRE M N) (hM : IsCP M) (hN : IsCP N)
    (R : Type) [Fintype R] [DecidableEq R] (ρ σ : Op (R × A)) (hρ : IsDensity ρ)
    (hσ : IsDensity σ) (hs : SuppLE ρ σ) :
    relEnt (ampR N ρ) (ampR N σ) ≤ relEnt (ampR M ρ) (ampR M σ) := by
  let e : Fin (Fintype.card R) ≃ R := (Fintype.equivFin R).symm
  have h1 := h (Fintype.card R) (ρ.submatrix (e.prodCongr (Equiv.refl A)) (e.prodCongr (Equiv.refl A)))
    (σ.submatrix (e.prodCongr (Equiv.refl A)) (e.prodCongr (Equiv.refl A)))
    (isDensity_sub _ hρ) (isDensity_sub _ hσ) ((suppLE_sub_iff _ ρ σ).mpr hs)
  rw [ampR_submatrix_equiv, ampR_submatrix_equiv, ampR_submatrix_equiv, ampR_submatrix_equiv,
    relEnt_sub _ _ _ (cp_gen hN R ρ hρ.1).1 (cp_gen hN R σ hσ.1).1,
    relEnt_sub _ _ _ (cp_gen hM R ρ hρ.1).1 (cp_gen hM R σ hσ.1).1] at h1
  exact h1

/-- `((x, y), z) ↦ ((x, z), y)`. -/
def sw (X Y Z : Type) : (X × Y) × Z ≃ (X × Z) × Y where
  toFun p := ((p.1.1, p.2), p.1.2)
  invFun p := ((p.1.1, p.2), p.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- `(x, (y, z)) ↦ ((x, z), y)`. -/
def e3 (X Y Z : Type) : X × (Y × Z) ≃ (X × Z) × Y where
  toFun p := ((p.1, p.2.2), p.2.1)
  invFun q := (q.1.1, (q.2, q.1.2))
  left_inv _ := rfl
  right_inv _ := rfl

/-- `((x, z), y) ↦ (x, (y, z))`. -/
def f1 (X Y Z : Type) : (X × Z) × Y ≃ X × (Y × Z) where
  toFun p := (p.1.1, (p.2, p.1.2))
  invFun q := ((q.1, q.2.2), q.2.1)
  left_inv _ := rfl
  right_inv _ := rfl

variable {A₁ A₂ C₁ C₂ : Type} [Fintype A₁] [DecidableEq A₁] [Fintype A₂] [DecidableEq A₂]
  [Fintype C₁] [DecidableEq C₁] [Fintype C₂] [DecidableEq C₂]

/-- `Φ₁ ⊗ Φ₂ = (Φ₁ on the first factor) ∘ (Φ₂ on the second factor)`. -/
lemma factor1 {R : Type} {Φ₁ : SOp A₁ C₁} {Φ₂ : SOp A₂ C₂} (h₁ : IsCLinear Φ₁) (h₂ : IsCLinear Φ₂)
    (X : Op (R × (A₁ × A₂))) :
    ampR (tensorMap Φ₁ Φ₂) X =
      (ampR Φ₁ ((ampR Φ₂ (X.submatrix (Equiv.prodAssoc R A₁ A₂) (Equiv.prodAssoc R A₁ A₂))).submatrix
        (sw R C₂ A₁) (sw R C₂ A₁))).submatrix (e3 R C₁ C₂) (e3 R C₁ C₂) := by
  ext ⟨x, c₁, c₂⟩ ⟨y, c₁', c₂'⟩
  rw [Matrix.submatrix_apply, ampR_apply h₁]
  simp only [Matrix.submatrix_apply, ampR_apply h₂]
  simp only [ampR, tensorMap, Matrix.of_apply, e3, sw, Equiv.coe_fn_mk, Equiv.prodAssoc_apply,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun a₁ _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun a₁' _ => ?_)
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl (fun a₂ _ => ?_)
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl (fun a₂' _ => ?_)
  ring

/-- `Φ₁ ⊗ Φ₂ = (Φ₂ on the second factor) ∘ (Φ₁ on the first factor)`. -/
lemma factor2 {R : Type} {Φ₁ : SOp A₁ C₁} {Φ₂ : SOp A₂ C₂} (h₁ : IsCLinear Φ₁) (h₂ : IsCLinear Φ₂)
    (X : Op (R × (A₁ × A₂))) :
    ampR (tensorMap Φ₁ Φ₂) X =
      (ampR Φ₂ ((ampR Φ₁ (X.submatrix (f1 R A₁ A₂) (f1 R A₁ A₂))).submatrix
        (sw R C₁ A₂) (sw R C₁ A₂))).submatrix (Equiv.prodAssoc R C₁ C₂).symm
          (Equiv.prodAssoc R C₁ C₂).symm := by
  ext ⟨x, c₁, c₂⟩ ⟨y, c₁', c₂'⟩
  rw [Matrix.submatrix_apply, ampR_apply h₂]
  simp only [Matrix.submatrix_apply, ampR_apply h₁]
  simp only [ampR, tensorMap, Matrix.of_apply, f1, sw, Equiv.coe_fn_mk, Equiv.prodAssoc_symm_apply,
    Fintype.sum_prod_type]
  have key : ∀ (f : A₁ → A₂ → A₁ → A₂ → ℂ),
      ∑ a₁, ∑ a₂, ∑ a₁', ∑ a₂', f a₁ a₂ a₁' a₂' = ∑ a₂, ∑ a₂', ∑ a₁, ∑ a₁', f a₁ a₂ a₁' a₂' := by
    intro f
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun a₂ _ => ?_)
    have : ∀ a₁, ∑ a₁', ∑ a₂', f a₁ a₂ a₁' a₂' = ∑ a₂', ∑ a₁', f a₁ a₂ a₁' a₂' :=
      fun a₁ => Finset.sum_comm
    simp_rw [this]
    exact Finset.sum_comm
  refine (key _).trans ?_
  refine Finset.sum_congr rfl (fun a₂ _ => ?_)
  refine Finset.sum_congr rfl (fun a₂' _ => ?_)
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl (fun a₁ _ => ?_)
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl (fun a₁' _ => ?_)
  ring

end C

/-! ## Part D: Eq. (S12), two pairs -/

theorem part1 {A₁ A₂ B₁ B₂ E₁ E₂ : Type} [Fintype A₁] [DecidableEq A₁] [Fintype A₂] [DecidableEq A₂]
    [Fintype B₁] [DecidableEq B₁] [Fintype B₂] [DecidableEq B₂] [Fintype E₁] [DecidableEq E₁]
    [Fintype E₂] [DecidableEq E₂]
    (M₁ : SOp A₁ E₁) (N₁ : SOp A₁ B₁) (M₂ : SOp A₂ E₂) (N₂ : SOp A₂ B₂)
    (hM₁ : IsChannel M₁) (hN₁ : IsChannel N₁) (hM₂ : IsChannel M₂) (hN₂ : IsChannel N₂)
    (h₁ : CRE M₁ N₁) (h₂ : CRE M₂ N₂) : CRE (tensorMap M₁ M₂) (tensorMap N₁ N₂) := by
  intro r ρ σ hρ hσ hs
  -- Step 1: replace `N₁` by `M₁`, with reference `Fin r × B₂`
  have s1 : relEnt (ampR (tensorMap N₁ N₂) ρ) (ampR (tensorMap N₁ N₂) σ) ≤
      relEnt (ampR (tensorMap M₁ N₂) ρ) (ampR (tensorMap M₁ N₂) σ) := by
    rw [factor1 hN₁.1 hN₂.1 ρ, factor1 hN₁.1 hN₂.1 σ, factor1 hM₁.1 hN₂.1 ρ,
      factor1 hM₁.1 hN₂.1 σ]
    have hρ₁ := isDensity_sub (sw (Fin r) B₂ A₁)
      (isDensity_ampR hN₂ (isDensity_sub (Equiv.prodAssoc (Fin r) A₁ A₂) hρ))
    have hσ₁ := isDensity_sub (sw (Fin r) B₂ A₁)
      (isDensity_ampR hN₂ (isDensity_sub (Equiv.prodAssoc (Fin r) A₁ A₂) hσ))
    have hs₁ := suppLE_sub (sw (Fin r) B₂ A₁)
      (suppLE_ampR hN₂.1 hN₂.2.1 (hρ.1.submatrix (Equiv.prodAssoc (Fin r) A₁ A₂))
        (hσ.1.submatrix (Equiv.prodAssoc (Fin r) A₁ A₂))
        (suppLE_sub (Equiv.prodAssoc (Fin r) A₁ A₂) hs))
    rw [relEnt_sub _ _ _ (cp_gen hN₁.2.1 _ _ hρ₁.1).1 (cp_gen hN₁.2.1 _ _ hσ₁.1).1,
      relEnt_sub _ _ _ (cp_gen hM₁.2.1 _ _ hρ₁.1).1 (cp_gen hM₁.2.1 _ _ hσ₁.1).1]
    exact cre_gen h₁ hM₁.2.1 hN₁.2.1 _ _ _ hρ₁ hσ₁ hs₁
  -- Step 2: replace `N₂` by `M₂`, with reference `Fin r × E₁`
  have s2 : relEnt (ampR (tensorMap M₁ N₂) ρ) (ampR (tensorMap M₁ N₂) σ) ≤
      relEnt (ampR (tensorMap M₁ M₂) ρ) (ampR (tensorMap M₁ M₂) σ) := by
    rw [factor2 hM₁.1 hN₂.1 ρ, factor2 hM₁.1 hN₂.1 σ, factor2 hM₁.1 hM₂.1 ρ,
      factor2 hM₁.1 hM₂.1 σ]
    have hρ₂ := isDensity_sub (sw (Fin r) E₁ A₂)
      (isDensity_ampR hM₁ (isDensity_sub (f1 (Fin r) A₁ A₂) hρ))
    have hσ₂ := isDensity_sub (sw (Fin r) E₁ A₂)
      (isDensity_ampR hM₁ (isDensity_sub (f1 (Fin r) A₁ A₂) hσ))
    have hs₂ := suppLE_sub (sw (Fin r) E₁ A₂)
      (suppLE_ampR hM₁.1 hM₁.2.1 (hρ.1.submatrix (f1 (Fin r) A₁ A₂))
        (hσ.1.submatrix (f1 (Fin r) A₁ A₂)) (suppLE_sub (f1 (Fin r) A₁ A₂) hs))
    rw [relEnt_sub _ _ _ (cp_gen hN₂.2.1 _ _ hρ₂.1).1 (cp_gen hN₂.2.1 _ _ hσ₂.1).1,
      relEnt_sub _ _ _ (cp_gen hM₂.2.1 _ _ hρ₂.1).1 (cp_gen hM₂.2.1 _ _ hσ₂.1).1]
    exact cre_gen h₂ hM₂.2.1 hN₂.2.1 _ _ _ hρ₂ hσ₂ hs₂
  exact s1.trans s2

/-! ## Part E: reindexed channels, tensor products of channels, tensor powers -/

section E

variable {A B E : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype E] [DecidableEq E]
variable {A' B' E' : Type} [Fintype A'] [DecidableEq A'] [Fintype B'] [DecidableEq B']
  [Fintype E'] [DecidableEq E']

/-- A map conjugated by reindexings of its input and output. -/
def conj (eA : A' ≃ A) (eB : B' ≃ B) (Φ : SOp A B) : SOp A' B' :=
  fun X => (Φ (X.submatrix eA.symm eA.symm)).submatrix eB eB

lemma ampR_conj {R : Type} (eA : A' ≃ A) (eB : B' ≃ B) (Φ : SOp A B) (X : Op (R × A')) :
    ampR (conj eA eB Φ) X =
      (ampR Φ (X.submatrix ((Equiv.refl R).prodCongr eA.symm) ((Equiv.refl R).prodCongr eA.symm))).submatrix
        ((Equiv.refl R).prodCongr eB) ((Equiv.refl R).prodCongr eB) := by
  ext x y
  rfl

lemma conj_channel {Φ : SOp A B} (h : IsChannel Φ) (eA : A' ≃ A) (eB : B' ≃ B) :
    IsChannel (conj eA eB Φ) := by
  refine ⟨⟨fun X Y => ?_, fun c X => ?_⟩, fun r X hX => ?_, fun X => ?_⟩
  · have : (X + Y).submatrix eA.symm eA.symm =
        X.submatrix eA.symm eA.symm + Y.submatrix eA.symm eA.symm := by ext; simp
    simp only [conj, this, h.1.1]
    ext; simp
  · have : (c • X).submatrix eA.symm eA.symm = c • X.submatrix eA.symm eA.symm := by ext; simp
    simp only [conj, this, h.1.2]
    ext; simp
  · rw [ampR_conj]
    exact (cp_gen h.2.1 _ _ (hX.submatrix _)).submatrix _
  · simp only [conj]
    rw [trace_sub_equiv, h.2.2, trace_sub_equiv]

lemma conj_cre {M : SOp A E} {N : SOp A B} (h : CRE M N) (hM : IsCP M) (hN : IsCP N)
    (eA : A' ≃ A) (eE : E' ≃ E) (eB : B' ≃ B) : CRE (conj eA eE M) (conj eA eB N) := by
  intro r ρ σ hρ hσ hs
  rw [ampR_conj, ampR_conj, ampR_conj, ampR_conj]
  have hρ' := isDensity_sub ((Equiv.refl (Fin r)).prodCongr eA.symm) hρ
  have hσ' := isDensity_sub ((Equiv.refl (Fin r)).prodCongr eA.symm) hσ
  have hs' := suppLE_sub ((Equiv.refl (Fin r)).prodCongr eA.symm) hs
  rw [relEnt_sub _ _ _ (cp_gen hN _ _ hρ'.1).1 (cp_gen hN _ _ hσ'.1).1,
    relEnt_sub _ _ _ (cp_gen hM _ _ hρ'.1).1 (cp_gen hM _ _ hσ'.1).1]
  exact h r _ _ hρ' hσ' hs'

lemma trace_single_one (i j : A) : (Matrix.single i j (1 : ℂ)).trace = if i = j then 1 else 0 := by
  by_cases hij : i = j
  · subst hij; simp [Matrix.trace, Matrix.single_apply]
  · simp [Matrix.trace, Matrix.single_apply, hij]

lemma tensorMap_channel {A₁ A₂ C₁ C₂ : Type} [Fintype A₁] [DecidableEq A₁] [Fintype A₂]
    [DecidableEq A₂] [Fintype C₁] [DecidableEq C₁] [Fintype C₂] [DecidableEq C₂]
    {Φ₁ : SOp A₁ C₁} {Φ₂ : SOp A₂ C₂} (h₁ : IsChannel Φ₁) (h₂ : IsChannel Φ₂) :
    IsChannel (tensorMap Φ₁ Φ₂) := by
  refine ⟨⟨fun X Y => ?_, fun c X => ?_⟩, fun r X hX => ?_, fun X => ?_⟩
  · ext y y'
    simp only [tensorMap, Matrix.of_apply, Matrix.add_apply, add_mul, Finset.sum_add_distrib]
  · ext y y'
    simp only [tensorMap, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
  · rw [factor1 h₁.1 h₂.1]
    exact (cp_gen h₁.2.1 _ _ ((cp_gen h₂.2.1 _ _ (hX.submatrix _)).submatrix _)).submatrix _
  · have key : ∀ x x' : A₁ × A₂, ∑ y : C₁ × C₂,
        Φ₁ (Matrix.single x.1 x'.1 1) y.1 y.1 * Φ₂ (Matrix.single x.2 x'.2 1) y.2 y.2 =
          if x = x' then 1 else 0 := by
      intro x x'
      simp only [Fintype.sum_prod_type]
      rw [← Finset.sum_mul_sum]
      have t1 := h₁.2.2 (Matrix.single x.1 x'.1 1)
      have t2 := h₂.2.2 (Matrix.single x.2 x'.2 1)
      rw [trace_single_one] at t1 t2
      unfold Matrix.trace at t1 t2
      simp only [Matrix.diag_apply] at t1 t2
      rw [t1, t2]
      rcases x with ⟨a, b⟩
      rcases x' with ⟨a', b'⟩
      by_cases ha : a = a' <;> by_cases hb : b = b' <;> simp [ha, hb]
    have hx : ∀ x : A₁ × A₂, ∑ y : C₁ × C₂, ∑ x' : A₁ × A₂, X x x' *
        (Φ₁ (Matrix.single x.1 x'.1 1) y.1 y.1 * Φ₂ (Matrix.single x.2 x'.2 1) y.2 y.2) = X x x := by
      intro x
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, key]
      simp
    show (tensorMap Φ₁ Φ₂ X).trace = X.trace
    unfold Matrix.trace
    simp only [Matrix.diag_apply, tensorMap, Matrix.of_apply]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun x _ => hx x)

/-- `Fin (n+1) → A ≃ A × (Fin n → A)` (head and tail). -/
def consE (n : ℕ) (A : Type) : (Fin (n + 1) → A) ≃ A × (Fin n → A) where
  toFun x := (x 0, Fin.tail x)
  invFun p := Fin.cons p.1 p.2
  left_inv x := Fin.cons_self_tail x
  right_inv p := by simp

lemma tensorPow_single (Φ : SOp A B) (n : ℕ) (u u' : Fin n → A) (z z' : Fin n → B) :
    tensorPow Φ n (Matrix.single u u' 1) z z' =
      ∏ i, Φ (Matrix.single (u i) (u' i) 1) (z i) (z' i) := by
  simp only [tensorPow, Matrix.of_apply, Matrix.single_apply, ite_and]
  simp

lemma tensorPow_succ (Φ : SOp A B) (n : ℕ) :
    tensorPow Φ (n + 1) = conj (consE n A) (consE n B) (tensorMap Φ (tensorPow Φ n)) := by
  funext X
  ext y y'
  simp only [conj, Matrix.submatrix_apply, tensorMap, Matrix.of_apply, tensorPow_single]
  simp only [tensorPow, Matrix.of_apply]
  refine Fintype.sum_equiv (consE n A) _ _ (fun x => ?_)
  refine Fintype.sum_equiv (consE n A) _ _ (fun x' => ?_)
  rw [Fin.prod_univ_succ]
  simp [consE, Fin.tail]

/-- `Fin 1 → A ≃ A`. -/
def oneE (A : Type) : (Fin 1 → A) ≃ A := Equiv.funUnique (Fin 1) A

lemma tensorPow_one {Φ : SOp A B} (h : IsCLinear Φ) :
    tensorPow Φ 1 = conj (oneE A) (oneE B) Φ := by
  funext X
  ext y y'
  simp only [conj, Matrix.submatrix_apply]
  rw [expand_apply h]
  simp only [tensorPow, Matrix.of_apply]
  refine Fintype.sum_equiv (oneE A) _ _ (fun x => ?_)
  refine Fintype.sum_equiv (oneE A) _ _ (fun x' => ?_)
  rw [Fin.prod_univ_one, Matrix.submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  rfl

end E

theorem part2 {A B E : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype E]
    [DecidableEq E] (M : SOp A E) (N : SOp A B) (hM : IsChannel M) (hN : IsChannel N)
    (h : CRE M N) : ∀ n : ℕ, 1 ≤ n → CRE (tensorPow M n) (tensorPow N n) := by
  have key : ∀ n : ℕ, CRE (tensorPow M (n + 1)) (tensorPow N (n + 1)) ∧
      IsChannel (tensorPow M (n + 1)) ∧ IsChannel (tensorPow N (n + 1)) := by
    intro n
    induction n with
    | zero =>
      rw [show (0 : ℕ) + 1 = 1 from rfl, tensorPow_one hM.1, tensorPow_one hN.1]
      exact ⟨conj_cre h hM.2.1 hN.2.1 _ _ _, conj_channel hM _ _, conj_channel hN _ _⟩
    | succ k ih =>
      obtain ⟨ihc, ihM, ihN⟩ := ih
      rw [tensorPow_succ M (k + 1), tensorPow_succ N (k + 1)]
      have hcM := tensorMap_channel hM ihM
      have hcN := tensorMap_channel hN ihN
      exact ⟨conj_cre (part1 M N (tensorPow M (k + 1)) (tensorPow N (k + 1)) hM hN ihM ihN h ihc)
        hcM.2.1 hcN.2.1 _ _ _, conj_channel hcM _ _, conj_channel hcN _ _⟩
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  exact (key k).1


/-! ## Part F: entropy as a trace, marginals of pure states -/

section F

open ShadowTomography.QuantumLB (vnEntropy)

/-- `g t = -t log₂ t`. -/
noncomputable def gEnt (t : ℝ) : ℝ := -(t * Real.logb 2 t)

variable {n : Type} [Fintype n] [DecidableEq n]

lemma trace_hermFun (f : ℝ → ℝ) (M : Op n) (hM : M.IsHermitian) :
    (hermFun f M).trace = ∑ i, ((f (hM.eigenvalues i) : ℝ) : ℂ) := by
  unfold hermFun
  rw [dif_pos hM, Matrix.trace_mul_cycle, Unitary.star_mul_self_of_mem hM.eigenvectorUnitary.2,
    Matrix.one_mul, Matrix.trace_diagonal]

lemma vnEntropy_eq_trace (M : Op n) (hM : M.IsHermitian) :
    vnEntropy M = (hermFun gEnt M).trace.re := by
  rw [trace_hermFun gEnt M hM]
  unfold vnEntropy
  rw [dif_pos hM, Complex.re_sum]
  simp only [Complex.ofReal_re, gEnt, Finset.sum_neg_distrib]

lemma spectrum_finite (M : Op n) (hM : M.IsHermitian) : (spectrum ℝ M).Finite := by
  rw [hM.spectrum_real_eq_range_eigenvalues]
  exact Set.finite_range _

lemma hermFun_eq_aeval (f : ℝ → ℝ) (M : Op n) (hM : M.IsHermitian) (p : Polynomial ℝ)
    (hp : ∀ x ∈ spectrum ℝ M, p.eval x = f x) : hermFun f M = Polynomial.aeval M p := by
  rw [hermFun_eq_cfc f M hM, ← cfc_polynomial p M hM]
  exact cfc_congr (fun x hx => (hp x hx).symm)

lemma trace_aeval (M : Op n) (p : Polynomial ℝ) :
    (Polynomial.aeval M p).trace =
      ∑ i ∈ Finset.range (p.natDegree + 1), (p.coeff i : ℂ) * (M ^ i).trace := by
  rw [Polynomial.aeval_eq_sum_range, Matrix.trace_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Matrix.trace_smul, Complex.real_smul]

lemma trace_pow_mul_comm {m k : Type} [Fintype m] [Fintype k] [DecidableEq m] [DecidableEq k]
    (A : Matrix m k ℂ) (B : Matrix k m ℂ) (i : ℕ) :
    ((A * B) ^ (i + 1)).trace = ((B * A) ^ (i + 1)).trace := by
  have h : (A * B) ^ (i + 1) = A * ((B * A) ^ i * B) := by
    induction i with
    | zero => simp
    | succ j ih =>
      rw [pow_succ, ih, pow_succ]
      simp only [Matrix.mul_assoc]
  rw [h, Matrix.trace_mul_comm, pow_succ, Matrix.mul_assoc]

/-- The two marginals of a pure state have the same entropy: `S(ΩΩ†) = S((Ω†Ω)ᵀ)`. -/
lemma vnEntropy_marg {m k : Type} [Fintype m] [DecidableEq m] [Fintype k] [DecidableEq k]
    (Ω : Matrix m k ℂ) : vnEntropy (Ω * Ωᴴ) = vnEntropy ((Ωᴴ * Ω)ᵀ) := by
  have hP : (Ω * Ωᴴ).IsHermitian := Matrix.isHermitian_mul_conjTranspose_self Ω
  have hQ : ((Ωᴴ * Ω)ᵀ).IsHermitian := (Matrix.isHermitian_conjTranspose_mul_self Ω).transpose
  set S : Finset ℝ := ((spectrum_finite _ hP).union (spectrum_finite _ hQ)).toFinset ∪ {0}
  set p := Lagrange.interpolate S id gEnt
  have hp : ∀ x ∈ S, p.eval x = gEnt x := fun x hx =>
    Lagrange.eval_interpolate_at_node gEnt (Set.injOn_id _) hx
  rw [vnEntropy_eq_trace _ hP, vnEntropy_eq_trace _ hQ,
    hermFun_eq_aeval gEnt _ hP p (fun x hx => hp x
      (Finset.mem_union_left _ ((Set.Finite.mem_toFinset _).mpr (Or.inl hx)))),
    hermFun_eq_aeval gEnt _ hQ p (fun x hx => hp x
      (Finset.mem_union_left _ ((Set.Finite.mem_toFinset _).mpr (Or.inr hx)))),
    trace_aeval, trace_aeval]
  congr 1
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rcases i with _ | i
  · have h0 : p.coeff 0 = 0 := by
      rw [Polynomial.coeff_zero_eq_eval_zero,
        hp 0 (Finset.mem_union_right _ (Finset.mem_singleton_self 0))]
      simp [gEnt]
    simp [h0]
  · rw [← Matrix.transpose_pow, Matrix.trace_transpose, trace_pow_mul_comm]

lemma hermFun_herm (f : ℝ → ℝ) (M : Op n) (hM : M.IsHermitian) : (hermFun f M).IsHermitian := by
  rw [hermFun_eq_cfc f M hM]
  exact cfc_predicate f M

lemma hermFun_sqrt_mul (ρ : Op n) (hρ : ρ.PosSemidef) :
    hermFun Real.sqrt ρ * hermFun Real.sqrt ρ = ρ := by
  rw [hermFun_eq_cfc _ _ hρ.1, ← cfc_mul Real.sqrt Real.sqrt ρ]
  conv_rhs => rw [← cfc_id' ℝ ρ hρ.1]
  apply cfc_congr
  intro x hx
  have : 0 ≤ x := by
    rw [hρ.1.spectrum_real_eq_range_eigenvalues] at hx
    obtain ⟨i, rfl⟩ := hx
    exact hρ.eigenvalues_nonneg i
  simp [Real.mul_self_sqrt this]

/-- `S(σ) = -Tr(σ ln σ)/ln 2`. -/
lemma vnEntropy_eq_log (σ : Op n) (hσ : σ.IsHermitian) :
    vnEntropy σ = -((σ * hermFun Real.log σ).trace.re / Real.log 2) := by
  have h1 : σ * hermFun Real.log σ = hermFun (fun x => x * Real.log x) σ := by
    rw [hermFun_eq_cfc _ _ hσ, hermFun_eq_cfc _ _ hσ]
    have hm := cfc_mul (fun x : ℝ => x) Real.log σ (by fun_prop)
      (by rw [continuousOn_iff_continuous_domRestrict]; fun_prop)
    rw [hm]
    congr 1
    exact (cfc_id' ℝ σ hσ).symm
  rw [h1, trace_hermFun _ _ hσ]
  unfold vnEntropy
  rw [dif_pos hσ, Complex.re_sum]
  simp only [Complex.ofReal_re, Real.logb, Finset.sum_div, ← Finset.sum_neg_distrib]
  congr 1
  funext i
  ring

end F


/-! ## Part G: Stinespring maps -/

section G

open ShadowTomography.QuantumLB (vnEntropy)
open BenyOreshkov.AQEC (stinespringMap stinespringComp)

variable {X Y K : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype K]
  [DecidableEq K]

lemma sMap_apply (W : Matrix (Y × K) X ℂ) (M : Op X) (y y' : Y) :
    stinespringMap W M y y' = ∑ k, ∑ a, ∑ a', W (y, k) a * M a a' * star (W (y', k) a') := by
  simp only [stinespringMap, WildeQIT.partialTraceRight, Matrix.of_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [Finset.sum_comm]

lemma sComp_apply (W : Matrix (Y × K) X ℂ) (M : Op X) (k k' : K) :
    stinespringComp W M k k' = ∑ y, ∑ a, ∑ a', W (y, k) a * M a a' * star (W (y, k') a') := by
  simp only [stinespringComp, WildeQIT.partialTraceLeft, Matrix.of_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  rw [Finset.sum_comm]

lemma sMap_linear (W : Matrix (Y × K) X ℂ) : IsCLinear (stinespringMap W) := by
  refine ⟨fun M N => ?_, fun c M => ?_⟩
  · ext y y'
    simp only [sMap_apply, Matrix.add_apply, mul_add, add_mul, Finset.sum_add_distrib]
  · ext y y'
    simp only [sMap_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun a _ =>
      Finset.sum_congr rfl (fun a' _ => by ring)))

lemma sComp_linear (W : Matrix (Y × K) X ℂ) : IsCLinear (stinespringComp W) := by
  refine ⟨fun M N => ?_, fun c M => ?_⟩
  · ext y y'
    simp only [sComp_apply, Matrix.add_apply, mul_add, add_mul, Finset.sum_add_distrib]
  · ext y y'
    simp only [sComp_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun a _ =>
      Finset.sum_congr rfl (fun a' _ => by ring)))

lemma sMap_tp (W : Matrix (Y × K) X ℂ) (hW : Wᴴ * W = 1) : IsTP (stinespringMap W) := by
  intro M
  have h1 : (stinespringMap W M).trace = (W * M * Wᴴ).trace := by
    simp only [stinespringMap, WildeQIT.partialTraceRight, Matrix.trace, Matrix.diag_apply,
      Matrix.of_apply]
    rw [Fintype.sum_prod_type]
  rw [h1, Matrix.trace_mul_cycle, hW, Matrix.one_mul]

lemma sComp_tp (W : Matrix (Y × K) X ℂ) (hW : Wᴴ * W = 1) : IsTP (stinespringComp W) := by
  intro M
  have h1 : (stinespringComp W M).trace = (W * M * Wᴴ).trace := by
    simp only [stinespringComp, WildeQIT.partialTraceLeft, Matrix.trace, Matrix.diag_apply,
      Matrix.of_apply]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
  rw [h1, Matrix.trace_mul_cycle, hW, Matrix.one_mul]

lemma sMap_cp (W : Matrix (Y × K) X ℂ) : IsCP (stinespringMap W) := by
  intro r M hM
  let V : K → Matrix (Fin r × Y) (Fin r × X) ℂ := fun k =>
    Matrix.of fun p q => if p.1 = q.1 then W (p.2, k) q.2 else 0
  have h : ampR (stinespringMap W) M = ∑ k, V k * M * (V k)ᴴ := by
    ext ⟨s, y⟩ ⟨s', y'⟩
    simp only [ampR, Matrix.of_apply, sMap_apply, Matrix.sum_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, V, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    simp [ite_mul, Finset.sum_mul, Finset.sum_ite_eq, Finset.mul_sum]
    rw [Finset.sum_eq_single s' (fun t _ ht => by simp [Ne.symm ht]) (by simp)]
    simp only [if_true]
    exact Finset.sum_comm
  rw [h]
  exact Matrix.posSemidef_sum _ (fun k _ => hM.mul_mul_conjTranspose_same (V k))

lemma sComp_cp (W : Matrix (Y × K) X ℂ) : IsCP (stinespringComp W) := by
  intro r M hM
  let V : Y → Matrix (Fin r × K) (Fin r × X) ℂ := fun y =>
    Matrix.of fun p q => if p.1 = q.1 then W (y, p.2) q.2 else 0
  have h : ampR (stinespringComp W) M = ∑ y, V y * M * (V y)ᴴ := by
    ext ⟨s, k⟩ ⟨s', k'⟩
    simp only [ampR, Matrix.of_apply, sComp_apply, Matrix.sum_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, V, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    simp [ite_mul, Finset.sum_mul, Finset.sum_ite_eq, Finset.mul_sum]
    rw [Finset.sum_eq_single s' (fun t _ ht => by simp [Ne.symm ht]) (by simp)]
    simp only [if_true]
    exact Finset.sum_comm
  rw [h]
  exact Matrix.posSemidef_sum _ (fun y _ => hM.mul_mul_conjTranspose_same (V y))

lemma sMap_channel (W : Matrix (Y × K) X ℂ) (hW : Wᴴ * W = 1) : IsChannel (stinespringMap W) :=
  ⟨sMap_linear W, sMap_cp W, sMap_tp W hW⟩

lemma sComp_channel (W : Matrix (Y × K) X ℂ) (hW : Wᴴ * W = 1) :
    IsChannel (stinespringComp W) :=
  ⟨sComp_linear W, sComp_cp W, sComp_tp W hW⟩

end G


/-! ## Part G2: the environment entropy equals the entropy of the complementary output -/

section G2

open ShadowTomography.QuantumLB (vnEntropy)
open BenyOreshkov.AQEC (stinespringMap stinespringComp)

variable {X Y K : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype K]
  [DecidableEq K]

lemma sum_star_mul (f g : X → ℂ) : (∑ a, f a) * star (∑ a, g a) = ∑ a, ∑ a', f a * star (g a') := by
  rw [star_sum, Finset.sum_mul_sum]

lemma sum4_perm {I J : Type} [Fintype I] [Fintype J] (f : J → I → I → I → ℂ) :
    ∑ y, ∑ a, ∑ a', ∑ r, f y a a' r = ∑ r, ∑ y, ∑ a', ∑ a, f y a a' r := by
  have inner : ∀ y, ∑ a, ∑ a', ∑ r, f y a a' r = ∑ r, ∑ a', ∑ a, f y a a' r := by
    intro y
    have h1 : ∀ a, ∑ a', ∑ r, f y a a' r = ∑ r, ∑ a', f y a a' r := fun a => Finset.sum_comm
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun r _ => ?_)
    exact Finset.sum_comm
  simp_rw [inner]
  exact Finset.sum_comm

/-- `S(E) = S(N^c(ρ))`: the entropy of `(id ⊗ N)(ψ_ρ)` equals that of the complementary output. -/
lemma env_eq (W : Matrix (Y × K) X ℂ) (ρ : Op X) (hρ : ρ.PosSemidef) :
    envEntropy (stinespringMap W) ρ = vnEntropy (stinespringComp W ρ) := by
  have hsqH : (hermFun Real.sqrt ρ).IsHermitian := hermFun_herm _ _ hρ.1
  have hsq2 : hermFun Real.sqrt ρ * hermFun Real.sqrt ρ = ρ := hermFun_sqrt_mul ρ hρ
  set sq := hermFun Real.sqrt ρ with hsq
  let Ω : Matrix (X × Y) K ℂ := Matrix.of fun p k => ∑ a, W (p.2, k) a * sq a p.1
  have h1 : ampR (R := X) (stinespringMap W) (purif ρ) = Ω * Ωᴴ := by
    ext ⟨r, y⟩ ⟨r', y'⟩
    simp only [ampR, Matrix.of_apply, sMap_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Ω, purif, ketbra, ← hsq]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [sum_star_mul]
    refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun a' _ => ?_))
    simp only [star_mul']
    ring
  have h2 : stinespringComp W ρ = (Ωᴴ * Ω)ᵀ := by
    ext k l
    rw [sComp_apply, Matrix.transpose_apply]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Ω, Matrix.of_apply,
      Fintype.sum_prod_type]
    have hρe : ∀ a a', ρ a a' = ∑ r, sq a r * star (sq a' r) := by
      intro a a'
      rw [← hsq2, Matrix.mul_apply]
      refine Finset.sum_congr rfl (fun r _ => ?_)
      congr 1
      have := congrFun (congrFun hsqH.eq r) a'
      rw [Matrix.conjTranspose_apply] at this
      exact this.symm
    simp_rw [hρe, Finset.mul_sum, Finset.sum_mul]
    rw [sum4_perm]
    refine Finset.sum_congr rfl (fun r _ => Finset.sum_congr rfl (fun y _ => ?_))
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [star_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun a' _ => ?_)
    simp only [star_mul']
    ring
  unfold envEntropy
  rw [h1, h2]
  exact vnEntropy_marg Ω

/-- For a pure input `|u⟩⟨u|`, both outputs have the same entropy. -/
lemma pure_eq (W : Matrix (Y × K) X ℂ) (u : X → ℂ) :
    vnEntropy (stinespringMap W (ketbra u)) = vnEntropy (stinespringComp W (ketbra u)) := by
  let Ω : Matrix Y K ℂ := Matrix.of fun y k => ∑ a, W (y, k) a * u a
  have h1 : stinespringMap W (ketbra u) = Ω * Ωᴴ := by
    ext y y'
    simp only [sMap_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Ω, Matrix.of_apply, ketbra]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [sum_star_mul]
    refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun a' _ => ?_))
    simp only [star_mul']
    ring
  have h2 : stinespringComp W (ketbra u) = (Ωᴴ * Ω)ᵀ := by
    ext k l
    rw [sComp_apply, Matrix.transpose_apply]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Ω, Matrix.of_apply, ketbra]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    rw [mul_comm, sum_star_mul]
    refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun a' _ => ?_))
    simp only [star_mul']
    ring
  rw [h1, h2]
  exact vnEntropy_marg Ω

end G2


/-! ## Part G3: Stinespring isometry of a tensor power -/

section G3

open BenyOreshkov.AQEC (stinespringMap stinespringComp)

variable {A B E : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype E]
  [DecidableEq E]

/-- `V^{⊗n}` with the output factors regrouped as `(B^n, E^n)`. -/
def tpow (V : Matrix (B × E) A ℂ) (n : ℕ) : Matrix ((Fin n → B) × (Fin n → E)) (Fin n → A) ℂ :=
  Matrix.of fun p a => ∏ i, V (p.1 i, p.2 i) (a i)

lemma sMap_single (V : Matrix (B × E) A ℂ) (c c' : A) (β β' : B) :
    stinespringMap V (Matrix.single c c' 1) β β' = ∑ ε, V (β, ε) c * star (V (β', ε) c') := by
  rw [sMap_apply]
  refine Finset.sum_congr rfl (fun ε _ => ?_)
  simp [Matrix.single_apply, ite_and, Finset.sum_ite_eq]

lemma sComp_single (V : Matrix (B × E) A ℂ) (c c' : A) (ε ε' : E) :
    stinespringComp V (Matrix.single c c' 1) ε ε' = ∑ β, V (β, ε) c * star (V (β, ε') c') := by
  rw [sComp_apply]
  refine Finset.sum_congr rfl (fun β _ => ?_)
  simp [Matrix.single_apply, ite_and, Finset.sum_ite_eq]

lemma sMap_tpow (V : Matrix (B × E) A ℂ) (n : ℕ) :
    stinespringMap (tpow V n) = tensorPow (stinespringMap V) n := by
  funext X
  ext b b'
  rw [sMap_apply]
  simp only [tensorPow, Matrix.of_apply, sMap_single, tpow]
  simp_rw [Fintype.prod_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun a' _ => Finset.sum_congr rfl (fun e _ => ?_))
  rw [star_prod, mul_comm (∏ i, V (b i, e i) (a i)), mul_assoc, ← Finset.prod_mul_distrib]

lemma sComp_tpow (V : Matrix (B × E) A ℂ) (n : ℕ) :
    stinespringComp (tpow V n) = tensorPow (stinespringComp V) n := by
  funext X
  ext e e'
  rw [sComp_apply]
  simp only [tensorPow, Matrix.of_apply, sComp_single, tpow]
  simp_rw [Fintype.prod_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun a' _ => Finset.sum_congr rfl (fun b _ => ?_))
  rw [star_prod, mul_comm (∏ i, V (b i, e i) (a i)), mul_assoc, ← Finset.prod_mul_distrib]

end G3


/-! ## Part H: private and coherent information of a channel dominated by its complement -/

section H

open ShadowTomography.QuantumLB (vnEntropy)
open BenyOreshkov.AQEC (stinespringMap stinespringComp)

variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

lemma cp_one {Φ : SOp A B} (hCP : IsCP Φ) {ρ : Op A} (hρ : ρ.PosSemidef) : (Φ ρ).PosSemidef := by
  let e : Unit × A ≃ A := Equiv.punitProd A
  have h := cp_gen hCP Unit (ρ.submatrix e e) (hρ.submatrix e)
  have h2 : ampR Φ (ρ.submatrix e e) =
      (Φ ρ).submatrix (Equiv.punitProd B) (Equiv.punitProd B) := by
    ext x y; rfl
  rw [h2] at h
  have := h.submatrix (Equiv.punitProd B).symm
  rwa [sub_sub_symm] at this

lemma cre_one {E : Type} [Fintype E] [DecidableEq E] {M : SOp A E} {N : SOp A B} (h : CRE M N)
    (hM : IsCP M) (hN : IsCP N) {ρ σ : Op A} (hρ : IsDensity ρ) (hσ : IsDensity σ)
    (hs : SuppLE ρ σ) : relEnt (N ρ) (N σ) ≤ relEnt (M ρ) (M σ) := by
  let e : Unit × A ≃ A := Equiv.punitProd A
  have h1 := cre_gen h hM hN Unit (ρ.submatrix e e) (σ.submatrix e e) (isDensity_sub e hρ)
    (isDensity_sub e hσ) (suppLE_sub e hs)
  have hamp : ∀ {C : Type} [Fintype C] [DecidableEq C] (Φ : SOp A C) (X : Op A),
      ampR Φ (X.submatrix e e) = (Φ X).submatrix (Equiv.punitProd C) (Equiv.punitProd C) := by
    intro C _ _ Φ X; ext x y; rfl
  rw [hamp, hamp, hamp, hamp, relEnt_sub _ _ _ (cp_one hN hρ.1).1 (cp_one hN hσ.1).1,
    relEnt_sub _ _ _ (cp_one hM hρ.1).1 (cp_one hM hσ.1).1] at h1
  exact h1

/-- The real-valued relative entropy expression. -/
noncomputable def Dr (ρ τ : Op A) : ℝ :=
  (ρ * (hermFun Real.log ρ - hermFun Real.log τ)).trace.re / Real.log 2

lemma relEnt_of_supp {ρ τ : Op A} (h : SuppLE ρ τ) : relEnt ρ τ = ((Dr ρ τ : ℝ) : EReal) := by
  unfold relEnt Dr
  rw [if_pos h]

lemma avg_psd {k : ℕ} (p : Fin k → ℝ) (σ : Fin k → Op A) (hp : ∀ u, 0 ≤ p u)
    (h : ∀ u, (σ u).PosSemidef) : (avgState p σ).PosSemidef := by
  unfold avgState
  exact Matrix.posSemidef_sum _ (fun u _ => (h u).smul (Complex.zero_le_real.mpr (hp u)))

lemma map_avg {Φ : SOp A B} (h : IsCLinear Φ) {k : ℕ} (p : Fin k → ℝ) (ρ : Fin k → Op A) :
    Φ (avgState p ρ) = avgState p (fun u => Φ (ρ u)) := by
  unfold avgState
  have : Φ (∑ u, ((p u : ℝ) : ℂ) • ρ u) = linOf Φ h (∑ u, ((p u : ℝ) : ℂ) • ρ u) := rfl
  rw [this, map_sum]
  refine Finset.sum_congr rfl (fun u _ => ?_)
  rw [map_smul]
  rfl

lemma avg_density {k : ℕ} (p : Fin k → ℝ) (ρ : Fin k → Op A) (hens : IsEnsemble p ρ) :
    IsDensity (avgState p ρ) := by
  refine ⟨avg_psd p ρ hens.1 (fun u => (hens.2.2 u).1), ?_⟩
  unfold avgState
  rw [Matrix.trace_sum]
  simp_rw [Matrix.trace_smul, (hens.2.2 _).2, smul_eq_mul, mul_one]
  rw [← Complex.ofReal_sum, hens.2.1, Complex.ofReal_one]

lemma holevo_eq {k : ℕ} (p : Fin k → ℝ) (σ : Fin k → Op A) (hσ : ∀ u, (σ u).IsHermitian)
    (havg : (avgState p σ).IsHermitian) :
    holevo p σ = ∑ u, p u * Dr (σ u) (avgState p σ) := by
  unfold holevo Dr
  rw [vnEntropy_eq_log _ havg]
  simp_rw [vnEntropy_eq_log _ (hσ _)]
  set L := hermFun Real.log (avgState p σ) with hL
  have htr : (avgState p σ * L).trace.re = ∑ u, p u * (σ u * L).trace.re := by
    unfold avgState
    rw [Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
  rw [htr]
  simp only [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re]
  have e1 : ∀ u, p u * (((σ u * hermFun Real.log (σ u)).trace.re - (σ u * L).trace.re) /
      Real.log 2) = p u * (σ u * hermFun Real.log (σ u)).trace.re / Real.log 2 -
        p u * (σ u * L).trace.re / Real.log 2 := fun u => by ring
  have e2 : ∀ u, p u * -((σ u * hermFun Real.log (σ u)).trace.re / Real.log 2) =
      -(p u * (σ u * hermFun Real.log (σ u)).trace.re / Real.log 2) := fun u => by ring
  simp_rw [e1, e2]
  rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.sum_div, ← Finset.sum_div]
  ring

lemma dom_ens {k : ℕ} (p : Fin k → ℝ) (ρ : Fin k → Op A) (hens : IsEnsemble p ρ) (u : Fin k)
    (hu : 0 < p u) : (((1 / p u : ℝ) : ℂ) • avgState p ρ - ρ u).PosSemidef := by
  have hsplit : avgState p ρ = ((p u : ℝ) : ℂ) • ρ u +
      ∑ v ∈ Finset.univ.erase u, ((p v : ℝ) : ℂ) • ρ v := by
    unfold avgState
    exact (Finset.add_sum_erase _ _ (Finset.mem_univ u)).symm
  have hc : ((1 / p u : ℝ) : ℂ) * ((p u : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, one_div, inv_mul_cancel₀ (ne_of_gt hu), Complex.ofReal_one]
  have : ((1 / p u : ℝ) : ℂ) • avgState p ρ - ρ u =
      ((1 / p u : ℝ) : ℂ) • ∑ v ∈ Finset.univ.erase u, ((p v : ℝ) : ℂ) • ρ v := by
    rw [hsplit, smul_add, smul_smul, hc, one_smul]
    abel
  rw [this]
  exact (Matrix.posSemidef_sum _ (fun v _ => (hens.2.2 v).1.smul
    (Complex.zero_le_real.mpr (hens.1 v)))).smul (Complex.zero_le_real.mpr (by positivity))

lemma supp_ens {C : Type} [Fintype C] [DecidableEq C] {Φ : SOp A C} (hΦ : IsChannel Φ) {k : ℕ}
    (p : Fin k → ℝ) (ρ : Fin k → Op A) (hens : IsEnsemble p ρ) (u : Fin k) (hu : 0 < p u) :
    SuppLE (Φ (ρ u)) (Φ (avgState p ρ)) := by
  have hd := dom_ens p ρ hens u hu
  have h2 : ((1 / p u : ℝ) : ℂ) • Φ (avgState p ρ) - Φ (ρ u) =
      Φ (((1 / p u : ℝ) : ℂ) • avgState p ρ - ρ u) := by
    rw [lin_sub hΦ.1, lin_smul hΦ.1]
  exact suppLE_of_dom (cp_one hΦ.2.1 (hens.2.2 u).1)
    (cp_one hΦ.2.1 (avg_psd p ρ hens.1 (fun v => (hens.2.2 v).1))) (1 / p u)
    (by rw [h2]; exact cp_one hΦ.2.1 hd)

lemma supp_ens0 {k : ℕ} (p : Fin k → ℝ) (ρ : Fin k → Op A) (hens : IsEnsemble p ρ) (u : Fin k)
    (hu : 0 < p u) : SuppLE (ρ u) (avgState p ρ) :=
  suppLE_of_dom (hens.2.2 u).1 (avg_psd p ρ hens.1 (fun v => (hens.2.2 v).1)) (1 / p u)
    (dom_ens p ρ hens u hu)

variable {X Y K : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype K]
  [DecidableEq K]

lemma privInfo_eq (W : Matrix (Y × K) X ℂ) {k : ℕ} (p : Fin k → ℝ) (ρ : Fin k → Op X)
    (hens : IsEnsemble p ρ) :
    privInfo (stinespringMap W) p ρ = holevo p (fun u => stinespringMap W (ρ u)) -
      holevo p (fun u => stinespringComp W (ρ u)) := by
  have havg : (avgState p ρ).PosSemidef := avg_psd p ρ hens.1 (fun u => (hens.2.2 u).1)
  have hu : ∀ u, envEntropy (stinespringMap W) (ρ u) = vnEntropy (stinespringComp W (ρ u)) :=
    fun u => env_eq W _ (hens.2.2 u).1
  unfold privInfo
  rw [env_eq W _ havg, map_avg (sComp_linear W)]
  simp_rw [hu]
  unfold holevo
  ring

lemma privInfo_nonpos (W : Matrix (Y × K) X ℂ) (hN : IsChannel (stinespringMap W))
    (hNc : IsChannel (stinespringComp W)) (hcre : CRE (stinespringComp W) (stinespringMap W))
    {k : ℕ} (p : Fin k → ℝ) (ρ : Fin k → Op X) (hens : IsEnsemble p ρ) :
    privInfo (stinespringMap W) p ρ ≤ 0 := by
  rw [privInfo_eq W p ρ hens]
  have hNρ : ∀ u, (stinespringMap W (ρ u)).PosSemidef := fun u => cp_one hN.2.1 (hens.2.2 u).1
  have hNcρ : ∀ u, (stinespringComp W (ρ u)).PosSemidef :=
    fun u => cp_one hNc.2.1 (hens.2.2 u).1
  rw [holevo_eq p _ (fun u => (hNρ u).1) (avg_psd p _ hens.1 hNρ).1,
    holevo_eq p _ (fun u => (hNcρ u).1) (avg_psd p _ hens.1 hNcρ).1, ← Finset.sum_sub_distrib]
  apply Finset.sum_nonpos
  intro u _
  rw [← mul_sub]
  rcases (hens.1 u).eq_or_lt with h0 | hpos
  · rw [← h0, zero_mul]
  · apply mul_nonpos_of_nonneg_of_nonpos (hens.1 u)
    rw [← map_avg hN.1, ← map_avg hNc.1]
    have h1 := cre_one hcre hNc.2.1 hN.2.1 (hens.2.2 u) (avg_density p ρ hens)
      (supp_ens0 p ρ hens u hpos)
    rw [relEnt_of_supp (supp_ens hN p ρ hens u hpos),
      relEnt_of_supp (supp_ens hNc p ρ hens u hpos)] at h1
    have := EReal.coe_le_coe_iff.mp h1
    linarith

lemma ketbra_psd (v : X → ℂ) : (ketbra v).PosSemidef := by
  have : ketbra v = Matrix.vecMulVec v (star v) := by
    ext x y; rfl
  rw [this]
  exact Matrix.posSemidef_vecMulVec_self_star v

lemma single_density (x₀ : X) : IsDensity (ketbra (Pi.single x₀ (1 : ℂ))) := by
  refine ⟨ketbra_psd _, ?_⟩
  simp [Matrix.trace, ketbra, Pi.single_apply]

lemma P1_zero [Nonempty X] (W : Matrix (Y × K) X ℂ) (hN : IsChannel (stinespringMap W))
    (hNc : IsChannel (stinespringComp W)) (hcre : CRE (stinespringComp W) (stinespringMap W)) :
    P1 (stinespringMap W) = 0 := by
  apply le_antisymm
  · unfold P1
    refine iSup_le (fun k => iSup_le (fun p => iSup_le (fun ρ => iSup_le (fun hens => ?_))))
    exact EReal.coe_nonpos.mpr (privInfo_nonpos W hN hNc hcre p ρ hens)
  · obtain ⟨x₀⟩ := ‹Nonempty X›
    have hρ₀ := single_density x₀
    have hens : IsEnsemble (fun _ : Fin 1 => (1 : ℝ)) (fun _ => ketbra (Pi.single x₀ (1 : ℂ))) :=
      ⟨fun _ => zero_le_one, by simp, fun _ => hρ₀⟩
    have hzero : privInfo (stinespringMap W) (fun _ : Fin 1 => (1 : ℝ))
        (fun _ => ketbra (Pi.single x₀ (1 : ℂ))) = 0 := by
      unfold privInfo holevo avgState
      simp
    unfold P1
    refine le_iSup_of_le 1 (le_iSup_of_le (fun _ => 1) (le_iSup_of_le
      (fun _ => ketbra (Pi.single x₀ (1 : ℂ))) (le_iSup_of_le hens ?_)))
    rw [hzero]
    simp

lemma coh_eq (W : Matrix (Y × K) X ℂ) (ρ : Op X) (hρ : ρ.PosSemidef) :
    cohInfo ρ (stinespringMap W) =
      vnEntropy (stinespringMap W ρ) - vnEntropy (stinespringComp W ρ) := by
  unfold cohInfo
  rw [env_eq W ρ hρ]

lemma coh_nonpos (W : Matrix (Y × K) X ℂ) (hN : IsChannel (stinespringMap W))
    (hNc : IsChannel (stinespringComp W)) (hcre : CRE (stinespringComp W) (stinespringMap W))
    (ρ : Op X) (hρ : IsDensity ρ) : cohInfo ρ (stinespringMap W) ≤ 0 := by
  have hH := hρ.1.1
  set U : Matrix X X ℂ := (hH.eigenvectorUnitary : Matrix X X ℂ) with hU
  let e := Fintype.equivFin X
  let p : Fin (Fintype.card X) → ℝ := fun j => hH.eigenvalues (e.symm j)
  let ρs : Fin (Fintype.card X) → Op X := fun j => ketbra (fun a => U a (e.symm j))
  have hUU : star U * U = 1 := Unitary.star_mul_self_of_mem hH.eigenvectorUnitary.2
  have hdens : ∀ j, IsDensity (ρs j) := by
    intro j
    refine ⟨ketbra_psd _, ?_⟩
    have h1 := congrFun (congrFun hUU (e.symm j)) (e.symm j)
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at h1
    simp only [Matrix.trace, Matrix.diag_apply, ketbra, Matrix.of_apply, ρs]
    rw [← h1]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Matrix.star_apply, mul_comm]
  have hsum : ∑ j, p j = 1 := by
    have h1 := hH.trace_eq_sum_eigenvalues
    rw [hρ.2] at h1
    have h2 : ∑ j, p j = ∑ i, hH.eigenvalues i := Equiv.sum_comp e.symm (fun i => hH.eigenvalues i)
    rw [h2]
    have h3 := congrArg Complex.re h1
    rw [Complex.re_sum] at h3
    simpa using h3.symm
  have hens : IsEnsemble p ρs := ⟨fun j => hρ.1.eigenvalues_nonneg _, hsum, hdens⟩
  have havg : avgState p ρs = ρ := by
    have hspec := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hspec
    have h2 : avgState p ρs = ∑ i, ((hH.eigenvalues i : ℝ) : ℂ) • ketbra (fun a => U a i) :=
      Equiv.sum_comp e.symm (fun i => ((hH.eigenvalues i : ℝ) : ℂ) • ketbra (fun a => U a i))
    rw [h2]
    conv_rhs => rw [hspec]
    ext a a'
    simp only [Matrix.sum_apply, Matrix.smul_apply, ketbra, Matrix.of_apply, smul_eq_mul,
      Matrix.mul_apply, Matrix.diagonal_apply, Function.comp_apply, Matrix.star_apply]
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp [RCLike.ofReal, hU]
    ring
  have hpriv := privInfo_nonpos W hN hNc hcre p ρs hens
  rw [privInfo_eq W p ρs hens] at hpriv
  unfold holevo at hpriv
  rw [← map_avg hN.1, ← map_avg hNc.1, havg] at hpriv
  have hpure : ∀ j, vnEntropy (stinespringMap W (ρs j)) = vnEntropy (stinespringComp W (ρs j)) :=
    fun j => pure_eq W _
  simp_rw [hpure] at hpriv
  rw [coh_eq W ρ hρ.1]
  linarith

lemma Q1_zero [Nonempty X] (W : Matrix (Y × K) X ℂ) (hN : IsChannel (stinespringMap W))
    (hNc : IsChannel (stinespringComp W)) (hcre : CRE (stinespringComp W) (stinespringMap W)) :
    Q1 (stinespringMap W) = 0 := by
  apply le_antisymm
  · unfold Q1
    refine iSup_le (fun ρ => iSup_le (fun hρ => ?_))
    exact EReal.coe_nonpos.mpr (coh_nonpos W hN hNc hcre ρ hρ)
  · obtain ⟨x₀⟩ := ‹Nonempty X›
    have hρ₀ := single_density x₀
    have h0 : cohInfo (ketbra (Pi.single x₀ (1 : ℂ))) (stinespringMap W) = 0 := by
      rw [coh_eq W _ hρ₀.1, pure_eq, sub_self]
    unfold Q1
    refine le_iSup_of_le (ketbra (Pi.single x₀ (1 : ℂ))) (le_iSup_of_le hρ₀ ?_)
    rw [h0]
    simp

end H



/-! ## Part M: compression of a channel to the support of its output -/

section M

variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

/-- A Hermitian matrix is bounded below by a multiple of `-1`. -/
lemma herm_shift {H : Matrix A A ℂ} (hH : H.IsHermitian) :
    ∃ c : ℝ, 0 ≤ c ∧ ((c : ℂ) • (1 : Matrix A A ℂ) + H).PosSemidef := by
  set ev := hH.eigenvalues
  set U : Matrix A A ℂ := (hH.eigenvectorUnitary : Matrix A A ℂ)
  refine ⟨∑ i, |ev i|, Finset.sum_nonneg (fun i _ => abs_nonneg _), ?_⟩
  have hspec := hH.spectral_theorem
  have hUU : U * star U = 1 := Unitary.mul_star_self_of_mem hH.eigenvectorUnitary.2
  have heq : ((∑ i, |ev i| : ℝ) : ℂ) • (1 : Matrix A A ℂ) + H =
      U * Matrix.diagonal (fun i => (((∑ j, |ev j|) + ev i : ℝ) : ℂ)) * Uᴴ := by
    conv_lhs => rw [hspec]
    rw [Unitary.conjStarAlgAut_apply, ← Matrix.star_eq_conjTranspose]
    have : Matrix.diagonal (fun i => (((∑ j, |ev j|) + ev i : ℝ) : ℂ)) =
        ((∑ i, |ev i| : ℝ) : ℂ) • (1 : Matrix A A ℂ) + Matrix.diagonal (RCLike.ofReal ∘ ev) := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp [Matrix.diagonal_apply_eq]
      · simp [Matrix.diagonal_apply_ne _ hij, hij]
    rw [this, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hUU]
  rw [heq]
  apply Matrix.PosSemidef.mul_mul_conjTranspose_same
  rw [Matrix.posSemidef_diagonal_iff]
  intro i
  have h1 : |ev i| ≤ ∑ j, |ev j| :=
    Finset.single_le_sum (fun j _ => abs_nonneg (ev j)) (Finset.mem_univ i)
  have h2 : -|ev i| ≤ ev i := neg_abs_le _
  exact Complex.zero_le_real.mpr (by linarith)

variable {N : SOp A B}

lemma rng_psd (hN : IsChannel N) {Z : Op A} (hZ : Z.PosSemidef) :
    LinearMap.range (N Z).mulVecLin ≤ LinearMap.range (N 1).mulVecLin := by
  obtain ⟨c, _, hc⟩ := psd_le_smul_one hZ
  have h1 : (c : ℂ) • N 1 - N Z = N ((c : ℂ) • 1 - Z) := by rw [lin_sub hN.1, lin_smul hN.1]
  exact suppLE_of_dom (cp_one hN.2.1 hZ) (cp_one hN.2.1 Matrix.PosSemidef.one) c
    (by rw [h1]; exact cp_one hN.2.1 hc)

lemma rng_mem {S : Submodule ℂ (B → ℂ)} {P Q : Op B}
    (hP : LinearMap.range P.mulVecLin ≤ S) (hQ : LinearMap.range Q.mulVecLin ≤ S) (c d : ℂ) :
    LinearMap.range (c • P + d • Q).mulVecLin ≤ S := by
  rintro y ⟨v, rfl⟩
  have e : (c • P + d • Q).mulVecLin v = c • P.mulVecLin v + d • Q.mulVecLin v := by
    simp [Matrix.add_mulVec, Matrix.smul_mulVec]
  rw [e]
  exact S.add_mem (S.smul_mem c (hP ⟨v, rfl⟩)) (S.smul_mem d (hQ ⟨v, rfl⟩))

lemma rng_herm (hN : IsChannel N) {H : Op A} (hH : H.IsHermitian) :
    LinearMap.range (N H).mulVecLin ≤ LinearMap.range (N 1).mulVecLin := by
  obtain ⟨c, _, hc⟩ := herm_shift hH
  have h1 : N H = (1 : ℂ) • N ((c : ℂ) • 1 + H) + (-(c : ℂ)) • N 1 := by
    rw [hN.1.1, lin_smul hN.1]
    simp
  rw [h1]
  exact rng_mem (rng_psd hN hc) le_rfl _ _

/-- The Hermitian parts of a matrix. -/
lemma herm_decomp (X : Op A) : X = (1 / 2 : ℂ) • (X + Xᴴ) + Complex.I • ((-Complex.I / 2) • (X - Xᴴ)) := by
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
  ring_nf
  rw [Complex.I_sq]
  ring

lemma herm1 (X : Op A) : ((1 / 2 : ℂ) • (X + Xᴴ)).IsHermitian := by
  unfold Matrix.IsHermitian
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose]
  simp [add_comm]

lemma herm2 (X : Op A) : ((-Complex.I / 2) • (X - Xᴴ)).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul,
    star_mul', star_sub, star_star, star_div₀, star_neg, Complex.star_def, Complex.conj_I,
    map_ofNat, Complex.conj_conj]
  ring

lemma herm_decomp' (X : Op A) :
    Xᴴ = (1 / 2 : ℂ) • (X + Xᴴ) - Complex.I • ((-Complex.I / 2) • (X - Xᴴ)) := by
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
  ring_nf
  rw [Complex.I_sq]
  ring

/-- The range of `N X` lies in the range of `N 1`. -/
lemma rng_all (hN : IsChannel N) (X : Op A) :
    LinearMap.range (N X).mulVecLin ≤ LinearMap.range (N 1).mulVecLin := by
  have h : N X = (1 : ℂ) • N ((1 / 2 : ℂ) • (X + Xᴴ)) +
      Complex.I • N ((-Complex.I / 2) • (X - Xᴴ)) := by
    rw [one_smul, ← lin_smul hN.1, ← hN.1.1, ← herm_decomp X]
  rw [h]
  exact rng_mem (rng_herm hN (herm1 X)) (rng_herm hN (herm2 X)) _ _

lemma herm_pres (hN : IsChannel N) {H : Op A} (hH : H.IsHermitian) : (N H).IsHermitian := by
  obtain ⟨c, _, hc⟩ := herm_shift hH
  have h1 : N H = N ((c : ℂ) • 1 + H) - (c : ℂ) • N 1 := by
    rw [hN.1.1, lin_smul hN.1]; abel
  rw [h1]
  have hA := (cp_one hN.2.1 hc).1
  have hB := (cp_one hN.2.1 Matrix.PosSemidef.one).1
  unfold Matrix.IsHermitian at hA hB ⊢
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, hA, hB, Complex.star_def,
    Complex.conj_ofReal]

/-- Channels preserve adjoints. -/
lemma adj_pres (hN : IsChannel N) (X : Op A) : N Xᴴ = (N X)ᴴ := by
  have hX : N X = N ((1 / 2 : ℂ) • (X + Xᴴ)) + Complex.I • N ((-Complex.I / 2) • (X - Xᴴ)) := by
    rw [← lin_smul hN.1, ← hN.1.1, ← herm_decomp X]
  have hXh : N Xᴴ = N ((1 / 2 : ℂ) • (X + Xᴴ)) - Complex.I • N ((-Complex.I / 2) • (X - Xᴴ)) := by
    conv_lhs => rw [herm_decomp' X]
    rw [lin_sub hN.1, lin_smul hN.1 Complex.I]
  rw [hXh, hX, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, (herm_pres hN (herm1 X)).eq,
    (herm_pres hN (herm2 X)).eq, Complex.star_def, Complex.conj_I, neg_smul, sub_eq_add_neg]

lemma proj_left {k : ℕ} {U : Matrix B (Fin k) ℂ} (hU : Uᴴ * U = 1) {P : Op B}
    (h : LinearMap.range P.mulVecLin ≤ LinearMap.range U.mulVecLin) : U * Uᴴ * P = P := by
  ext i j
  obtain ⟨w, hw⟩ := h ⟨Pi.single j 1, rfl⟩
  simp only [Matrix.mulVecLin_apply] at hw
  have e1 : (U * Uᴴ * P) i j = ((U * Uᴴ * P) *ᵥ Pi.single j 1) i := by
    simp [Matrix.mulVec_single_one]
  have e2 : P i j = (P *ᵥ Pi.single j 1) i := by simp [Matrix.mulVec_single_one]
  rw [e1, e2, ← Matrix.mulVec_mulVec, ← hw, Matrix.mulVec_mulVec, Matrix.mul_assoc, hU,
    Matrix.mul_one]

lemma proj_right {k : ℕ} {U : Matrix B (Fin k) ℂ} (hU : Uᴴ * U = 1) {P : Op B}
    (h : LinearMap.range Pᴴ.mulVecLin ≤ LinearMap.range U.mulVecLin) : P * (U * Uᴴ) = P := by
  have := congrArg Matrix.conjTranspose (proj_left hU h)
  rwa [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.conjTranspose_conjTranspose] at this

/-- The compressed map `X ↦ U† N(X) U`. -/
def compr {k : ℕ} (U : Matrix B (Fin k) ℂ) (N : SOp A B) : SOp A (Fin k) :=
  fun X => Uᴴ * N X * U

/-- `id_R ⊗ U` as a block-diagonal matrix. -/
def blk (R : Type) [DecidableEq R] {k : ℕ} (U : Matrix B (Fin k) ℂ) :
    Matrix (R × B) (R × Fin k) ℂ :=
  Matrix.of fun p q => if p.1 = q.1 then U p.2 q.2 else 0

lemma ampR_compr {R : Type} [Fintype R] [DecidableEq R] {k : ℕ} (U : Matrix B (Fin k) ℂ)
    (N : SOp A B) (Y : Op (R × A)) :
    ampR (compr U N) Y = (blk R U)ᴴ * ampR N Y * blk R U := by
  ext ⟨s, j⟩ ⟨s', j'⟩
  simp only [ampR, compr, Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, blk,
    Fintype.sum_prod_type]
  simp only [apply_ite star, star_zero, ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_mul]
  rw [Finset.sum_eq_single s' (fun x _ hx => by simp [hx]) (by simp)]
  simp only [if_true]
  refine Finset.sum_congr rfl (fun x1 _ => ?_)
  rw [Finset.sum_eq_single s (fun x2 _ hx2 => by simp [hx2]) (by simp)]
  simp only [if_true]

lemma compr_channel (hN : IsChannel N) {k : ℕ} {U : Matrix B (Fin k) ℂ} (hU : Uᴴ * U = 1)
    (hr : LinearMap.range U.mulVecLin = LinearMap.range (N 1).mulVecLin) :
    IsChannel (compr U N) := by
  refine ⟨⟨fun X Y => ?_, fun c X => ?_⟩, fun r Y hY => ?_, fun X => ?_⟩
  · simp only [compr, hN.1.1, Matrix.mul_add, Matrix.add_mul]
  · simp only [compr, lin_smul hN.1, Matrix.mul_smul, Matrix.smul_mul]
  · rw [ampR_compr]
    exact (cp_gen hN.2.1 _ Y hY).conjTranspose_mul_mul_same _
  · show (Uᴴ * N X * U).trace = X.trace
    rw [Matrix.trace_mul_cycle, proj_left hU (by rw [hr]; exact rng_all hN X), hN.2.2]

lemma compr_pd (hN : IsChannel N) {k : ℕ} {U : Matrix B (Fin k) ℂ} (hU : Uᴴ * U = 1)
    (hr : LinearMap.range U.mulVecLin = LinearMap.range (N 1).mulVecLin) :
    (Uᴴ * N 1 * U).PosDef := by
  have hP : (N 1).PosSemidef := cp_one hN.2.1 Matrix.PosSemidef.one
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ (fun w hw => ?_)
  · unfold Matrix.IsHermitian
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hP.1.eq, Matrix.mul_assoc]
  · set v := U *ᵥ w with hv
    have hvw : Uᴴ *ᵥ v = w := by rw [hv, Matrix.mulVec_mulVec, hU, Matrix.one_mulVec]
    have hv0 : v ≠ 0 := by
      intro h; apply hw; rw [← hvw, h, Matrix.mulVec_zero]
    have e : star w ⬝ᵥ ((Uᴴ * N 1 * U) *ᵥ w) = star v ⬝ᵥ (N 1 *ᵥ v) := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← hv, Matrix.dotProduct_mulVec,
        Matrix.star_mulVec]
    rw [e]
    refine lt_of_le_of_ne (hP.dotProduct_mulVec_nonneg v) (fun h0 => hv0 ?_)
    have hN1v : N 1 *ᵥ v = 0 := (hP.dotProduct_mulVec_zero_iff v).mp h0.symm
    obtain ⟨u, hu⟩ : v ∈ LinearMap.range (N 1).mulVecLin := by rw [← hr]; exact ⟨w, rfl⟩
    rw [Matrix.mulVecLin_apply] at hu
    have : star v ⬝ᵥ v = 0 := by
      rw [← hu, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, hP.1.eq, hu, hN1v, dotProduct_zero]
    exact dotProduct_star_self_eq_zero.mp this

end M

/-! ### Isometric compression of the relative entropy -/

section Compr

variable {m q : Type} [Fintype m] [DecidableEq m] [Fintype q] [DecidableEq q]

lemma compr_pow {W : Matrix m q ℂ} (hW : Wᴴ * W = 1) {X : Matrix m m ℂ}
    (hX : W * Wᴴ * X = X) (i : ℕ) : Wᴴ * X ^ (i + 1) * W = (Wᴴ * X * W) ^ (i + 1) := by
  induction i with
  | zero => simp
  | succ j ih =>
    rw [pow_succ X (j + 1), pow_succ (Wᴴ * X * W) (j + 1), ← ih]
    have e : X ^ (j + 1) * X = X ^ (j + 1) * (W * Wᴴ * X) := by rw [hX]
    rw [e]
    simp only [Matrix.mul_assoc]

lemma compr_aeval {W : Matrix m q ℂ} (hW : Wᴴ * W = 1) {X : Matrix m m ℂ}
    (hX : W * Wᴴ * X = X) (p : Polynomial ℝ) (hp : p.coeff 0 = 0) :
    Wᴴ * Polynomial.aeval X p * W = Polynomial.aeval (Wᴴ * X * W) p := by
  rw [Polynomial.aeval_eq_sum_range, Polynomial.aeval_eq_sum_range, Matrix.mul_sum,
    Matrix.sum_mul]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rcases i with _ | i
  · simp [hp]
  · rw [Matrix.mul_smul, Matrix.smul_mul, compr_pow hW hX]

/-- Functional calculus commutes with compression to a corner containing the support. -/
lemma hermFun_compr {W : Matrix m q ℂ} (hW : Wᴴ * W = 1) {X : Matrix m m ℂ} (hXh : X.IsHermitian)
    (hX : W * Wᴴ * X = X) (f : ℝ → ℝ) (hf : f 0 = 0) :
    hermFun f (Wᴴ * X * W) = Wᴴ * hermFun f X * W := by
  have hX' : (Wᴴ * X * W).IsHermitian := by
    unfold Matrix.IsHermitian
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hXh.eq, Matrix.mul_assoc]
  set S : Finset ℝ := ((spectrum_finite _ hXh).union (spectrum_finite _ hX')).toFinset ∪ {0}
  set p := Lagrange.interpolate S id f
  have hp : ∀ x ∈ S, p.eval x = f x := fun x hx =>
    Lagrange.eval_interpolate_at_node f (Set.injOn_id _) hx
  have hp0 : p.coeff 0 = 0 := by
    rw [Polynomial.coeff_zero_eq_eval_zero,
      hp 0 (Finset.mem_union_right _ (Finset.mem_singleton_self 0)), hf]
  rw [hermFun_eq_aeval f _ hX' p (fun x hx => hp x
      (Finset.mem_union_left _ ((Set.Finite.mem_toFinset _).mpr (Or.inr hx)))),
    hermFun_eq_aeval f _ hXh p (fun x hx => hp x
      (Finset.mem_union_left _ ((Set.Finite.mem_toFinset _).mpr (Or.inl hx)))),
    compr_aeval hW hX p hp0]

lemma suppLE_compr {W : Matrix m q ℂ} (hW : Wᴴ * W = 1) {X Y : Matrix m m ℂ}
    (hXl : W * Wᴴ * X = X) (hXr : X * (W * Wᴴ) = X) (hYl : W * Wᴴ * Y = Y)
    (hYr : Y * (W * Wᴴ) = Y) : SuppLE (Wᴴ * X * W) (Wᴴ * Y * W) ↔ SuppLE X Y := by
  constructor
  · intro h
    rintro y ⟨v, rfl⟩
    obtain ⟨z, hz⟩ := h ⟨Wᴴ *ᵥ v, rfl⟩
    simp only [Matrix.mulVecLin_apply] at hz ⊢
    refine ⟨W *ᵥ z, ?_⟩
    simp only [Matrix.mulVecLin_apply]
    have e1 : X *ᵥ v = W *ᵥ ((Wᴴ * X * W) *ᵥ (Wᴴ *ᵥ v)) := by
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      conv_lhs => rw [← hXl, ← hXr]
      simp only [Matrix.mul_assoc]
    have e2 : Y *ᵥ (W *ᵥ z) = W *ᵥ ((Wᴴ * Y * W) *ᵥ z) := by
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      conv_lhs => rw [← hYl]
      simp only [Matrix.mul_assoc]
    rw [e1, e2, hz]
  · intro h
    rintro y ⟨w, rfl⟩
    obtain ⟨z, hz⟩ := h ⟨W *ᵥ w, rfl⟩
    simp only [Matrix.mulVecLin_apply] at hz ⊢
    refine ⟨Wᴴ *ᵥ z, ?_⟩
    simp only [Matrix.mulVecLin_apply]
    have e1 : (Wᴴ * X * W) *ᵥ w = Wᴴ *ᵥ (X *ᵥ (W *ᵥ w)) := by
      simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    have e2 : (Wᴴ * Y * W) *ᵥ (Wᴴ *ᵥ z) = Wᴴ *ᵥ (Y *ᵥ z) := by
      simp only [Matrix.mulVec_mulVec]
      conv_rhs => rw [← hYr]
      simp only [Matrix.mul_assoc]
    rw [e1, e2, ← hz]

lemma relEnt_compr {W : Matrix m q ℂ} (hW : Wᴴ * W = 1) {X Y : Matrix m m ℂ}
    (hXh : X.IsHermitian) (hYh : Y.IsHermitian)
    (hXl : W * Wᴴ * X = X) (hXr : X * (W * Wᴴ) = X) (hYl : W * Wᴴ * Y = Y)
    (hYr : Y * (W * Wᴴ) = Y) : relEnt (Wᴴ * X * W) (Wᴴ * Y * W) = relEnt X Y := by
  unfold relEnt
  rw [hermFun_compr hW hXh hXl Real.log Real.log_zero, hermFun_compr hW hYh hYl Real.log Real.log_zero]
  have htr : (Wᴴ * X * W * (Wᴴ * hermFun Real.log X * W - Wᴴ * hermFun Real.log Y * W)).trace =
      (X * (hermFun Real.log X - hermFun Real.log Y)).trace := by
    have e : Wᴴ * X * W * (Wᴴ * hermFun Real.log X * W - Wᴴ * hermFun Real.log Y * W) =
        Wᴴ * (X * (W * Wᴴ) * (hermFun Real.log X - hermFun Real.log Y)) * W := by
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    rw [e, hXr, Matrix.trace_mul_cycle, ← Matrix.mul_assoc, hXl]
  rw [htr]
  by_cases h : SuppLE X Y
  · rw [if_pos h, if_pos ((suppLE_compr hW hXl hXr hYl hYr).mpr h)]
  · rw [if_neg h, if_neg (fun h' => h ((suppLE_compr hW hXl hXr hYl hYr).mp h'))]

end Compr

/-! ### The block isometry `id_R ⊗ U` -/

section Blk

variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

lemma blk_mul {R : Type} [Fintype R] [DecidableEq R] {k : ℕ} (U : Matrix B (Fin k) ℂ) :
    blk R U * (blk R U)ᴴ = Matrix.of fun p q => if p.1 = q.1 then (U * Uᴴ) p.2 q.2 else 0 := by
  ext ⟨s, b⟩ ⟨t, c⟩
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, blk, Matrix.of_apply,
    Fintype.sum_prod_type]
  by_cases hst : s = t
  · subst hst
    simp only [if_true]
    rw [Finset.sum_eq_single s (fun t₁ _ ht => by simp [Ne.symm ht]) (by simp)]
    simp
  · simp only [hst, if_false]
    apply Finset.sum_eq_zero
    intro t₁ _
    apply Finset.sum_eq_zero
    intro j _
    by_cases h1 : s = t₁
    · subst h1; simp [Ne.symm hst]
    · simp [h1]

lemma blk_iso {R : Type} [Fintype R] [DecidableEq R] {k : ℕ} {U : Matrix B (Fin k) ℂ}
    (hU : Uᴴ * U = 1) : (blk R U)ᴴ * blk R U = 1 := by
  ext ⟨s, j⟩ ⟨t, j'⟩
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, blk, Matrix.of_apply,
    Fintype.sum_prod_type]
  have hUe := congrFun (congrFun hU j) j'
  rw [Matrix.mul_apply] at hUe
  simp only [Matrix.conjTranspose_apply] at hUe
  rw [Finset.sum_eq_single s (fun t₁ _ ht => by simp [ht]) (by simp)]
  by_cases hst : s = t
  · subst hst
    simp only [if_true, Matrix.one_apply, Prod.mk.injEq, true_and]
    rw [hUe, Matrix.one_apply]
  · simp [hst, Matrix.one_apply]

lemma blk_proj {R : Type} [Fintype R] [DecidableEq R] {k : ℕ} {U : Matrix B (Fin k) ℂ}
    {N : SOp A B} (hproj : ∀ Z, U * Uᴴ * N Z = N Z) (Y : Op (R × A)) :
    blk R U * (blk R U)ᴴ * ampR N Y = ampR N Y := by
  rw [blk_mul]
  ext ⟨s, b⟩ ⟨s', b'⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Matrix.of_apply]
  rw [Finset.sum_eq_single s (fun t _ ht => by simp [Ne.symm ht]) (by simp)]
  simp only [if_true]
  have := congrFun (congrFun (hproj (Matrix.of fun a a' => Y (s, a) (s', a'))) b) b'
  rw [Matrix.mul_apply] at this
  exact this

lemma blk_projR {R : Type} [Fintype R] [DecidableEq R] {k : ℕ} {U : Matrix B (Fin k) ℂ}
    {N : SOp A B} (hproj : ∀ Z, U * Uᴴ * N Z = N Z) (Y : Op (R × A))
    (hY : (ampR N Y).IsHermitian) :
    ampR N Y * (blk R U * (blk R U)ᴴ) = ampR N Y := by
  have h := congrArg Matrix.conjTranspose (blk_proj (R := R) hproj Y)
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    hY.eq] at h
  exact h

lemma cre_compr {E : Type} [Fintype E] [DecidableEq E] {M : SOp A E} {N : SOp A B}
    (hM : IsChannel M) (hN : IsChannel N) {kB kE : ℕ} {UB : Matrix B (Fin kB) ℂ}
    {UE : Matrix E (Fin kE) ℂ} (hUB : UBᴴ * UB = 1) (hUE : UEᴴ * UE = 1)
    (hUBr : LinearMap.range UB.mulVecLin = LinearMap.range (N 1).mulVecLin)
    (hUEr : LinearMap.range UE.mulVecLin = LinearMap.range (M 1).mulVecLin)
    (h : CRE (compr UE M) (compr UB N)) : CRE M N := by
  intro r ρ σ hρ hσ hs
  have h1 := h r ρ σ hρ hσ hs
  rw [ampR_compr, ampR_compr, ampR_compr, ampR_compr] at h1
  have pN : ∀ Z, UB * UBᴴ * N Z = N Z := fun Z => proj_left hUB (by rw [hUBr]; exact rng_all hN Z)
  have pM : ∀ Z, UE * UEᴴ * M Z = M Z := fun Z => proj_left hUE (by rw [hUEr]; exact rng_all hM Z)
  have hNρ := (cp_gen hN.2.1 _ ρ hρ.1).1
  have hNσ := (cp_gen hN.2.1 _ σ hσ.1).1
  have hMρ := (cp_gen hM.2.1 _ ρ hρ.1).1
  have hMσ := (cp_gen hM.2.1 _ σ hσ.1).1
  rw [relEnt_compr (blk_iso hUB) hNρ hNσ (blk_proj pN ρ) (blk_projR pN ρ hNρ) (blk_proj pN σ)
      (blk_projR pN σ hNσ),
    relEnt_compr (blk_iso hUE) hMρ hMσ (blk_proj pM ρ) (blk_projR pM ρ hMρ) (blk_proj pM σ)
      (blk_projR pM σ hMσ)] at h1
  exact h1

end Blk

/-! ### The compressed shadow map -/

section Sh

variable {B E : Type} [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E]

/-- `J'(Y) = U_E† J(U_B Y U_B†) U_E`. -/
def shc {kB kE : ℕ} (UB : Matrix B (Fin kB) ℂ) (UE : Matrix E (Fin kE) ℂ) (J : SOp B E) :
    SOp (Fin kB) (Fin kE) :=
  fun Y => UEᴴ * J (UB * Y * UBᴴ) * UE

lemma blk_conj_apply {R : Type} [Fintype R] [DecidableEq R] {k : ℕ} (U : Matrix B (Fin k) ℂ)
    (Y : Op (R × Fin k)) (s s' : R) :
    (Matrix.of fun b b' => (blk R U * Y * (blk R U)ᴴ) (s, b) (s', b')) =
      U * (Matrix.of fun j j' => Y (s, j) (s', j')) * Uᴴ := by
  ext b b'
  simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, blk,
    Fintype.sum_prod_type]
  simp only [apply_ite star, star_zero, ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_mul]
  rw [Finset.sum_eq_single s' (fun t _ ht => by simp [Ne.symm ht]) (by simp)]
  simp only [if_true]
  refine Finset.sum_congr rfl (fun j' _ => ?_)
  rw [Finset.sum_eq_single s (fun t _ ht => by simp [Ne.symm ht]) (by simp)]
  simp only [if_true]

lemma ampR_shc {R : Type} [Fintype R] [DecidableEq R] {kB kE : ℕ} (UB : Matrix B (Fin kB) ℂ)
    (UE : Matrix E (Fin kE) ℂ) (J : SOp B E) (Y : Op (R × Fin kB)) :
    ampR (shc UB UE J) Y = (blk R UE)ᴴ * ampR J (blk R UB * Y * (blk R UB)ᴴ) * blk R UE := by
  have h1 : ampR (shc UB UE J) Y = ampR (compr UE J) (blk R UB * Y * (blk R UB)ᴴ) := by
    ext ⟨s, e⟩ ⟨s', e'⟩
    simp only [ampR, Matrix.of_apply, shc, compr]
    rw [blk_conj_apply]
  rw [h1, ampR_compr]

end Sh

/-! ### Variance under compression and the adjoint of the compressed shadow map -/

section Var

variable {m q : Type} [Fintype m] [DecidableEq m] [Fintype q] [DecidableEq q]

lemma var_compr_eq {W : Matrix m q ℂ} (hW : Wᴴ * W = 1) (θ : Matrix m m ℂ) (Y : Matrix q q ℂ) :
    variance (Wᴴ * θ * W) Y = variance θ (W * Y * Wᴴ) := by
  unfold variance
  have hYY : W * Y * Wᴴ * (W * Y * Wᴴ) = W * (Y * Y) * Wᴴ := by
    calc W * Y * Wᴴ * (W * Y * Wᴴ) = W * Y * (Wᴴ * W) * Y * Wᴴ := by
          simp only [Matrix.mul_assoc]
      _ = W * (Y * Y) * Wᴴ := by rw [hW]; simp only [Matrix.mul_one, Matrix.mul_assoc]
  have h1 : (Wᴴ * θ * W * (Y * Y)).trace = (θ * (W * Y * Wᴴ * (W * Y * Wᴴ))).trace := by
    rw [hYY]
    simp only [Matrix.mul_assoc]
    rw [Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  have h2 : (Wᴴ * θ * W * Y).trace = (θ * (W * Y * Wᴴ)).trace := by
    simp only [Matrix.mul_assoc]
    rw [Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  rw [h1, h2]

lemma var_compr_le {W : Matrix m q ℂ} (hW : Wᴴ * W = 1) {θ K : Matrix m m ℂ}
    (hθ : θ.PosSemidef) (hθl : W * Wᴴ * θ = θ) (hθr : θ * (W * Wᴴ) = θ) (hK : K.IsHermitian) :
    variance (Wᴴ * θ * W) (Wᴴ * K * W) ≤ variance θ K := by
  have hPP : W * Wᴴ * (W * Wᴴ) = W * Wᴴ := by
    calc W * Wᴴ * (W * Wᴴ) = W * (Wᴴ * W) * Wᴴ := by simp only [Matrix.mul_assoc]
      _ = W * Wᴴ := by rw [hW, Matrix.mul_one]
  have hPh : (W * Wᴴ)ᴴ = W * Wᴴ := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have tr1 : ∀ X : Matrix m m ℂ, (Wᴴ * X * W).trace = (X * (W * Wᴴ)).trace := by
    intro X; rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]
  have hm1 : (Wᴴ * θ * W * (Wᴴ * K * W)).trace = (θ * K).trace := by
    have e : Wᴴ * θ * W * (Wᴴ * K * W) = Wᴴ * (θ * (W * Wᴴ) * K) * W := by
      simp only [Matrix.mul_assoc]
    rw [e, tr1, hθr, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hθl]
  have hm2 : (Wᴴ * θ * W * ((Wᴴ * K * W) * (Wᴴ * K * W))).trace =
      (θ * (W * Wᴴ) * K * (W * Wᴴ) * K * (W * Wᴴ)).trace := by
    have e : Wᴴ * θ * W * ((Wᴴ * K * W) * (Wᴴ * K * W)) =
        Wᴴ * (θ * (W * Wᴴ) * K * (W * Wᴴ) * K) * W := by
      simp only [Matrix.mul_assoc]
    rw [e, tr1]
  have hK2 : (θ * (K * K)).trace = (θ * (W * Wᴴ) * K * K * (W * Wᴴ)).trace := by
    have e : θ * (K * K) = (W * Wᴴ) * (θ * (W * Wᴴ) * K * K) := by
      rw [← Matrix.mul_assoc (W * Wᴴ) _ _, ← Matrix.mul_assoc (W * Wᴴ) _ _,
        ← Matrix.mul_assoc (W * Wᴴ) _ _, hθl, hθr, Matrix.mul_assoc]
    rw [e, Matrix.trace_mul_comm]
  set P := W * Wᴴ with hP
  set C := P * K * (1 - P) with hC
  have hCC : C * Cᴴ = P * K * K * P - P * K * P * K * P := by
    have h1 : (1 - P)ᴴ = 1 - P := by rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hPh]
    have h2 : (1 - P) * (1 - P) = 1 - P := by
      rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
        Matrix.one_mul, hPP]
      abel
    rw [hC, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, h1, hK.eq, hPh]
    have : P * K * (1 - P) * ((1 - P) * (K * P)) = P * K * ((1 - P) * (1 - P)) * K * P := by
      simp only [Matrix.mul_assoc]
    rw [this, h2]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_assoc]
  have hdiff : (θ * P * K * K * P).trace - (θ * P * K * P * K * P).trace = (Cᴴ * θ * C).trace := by
    rw [← Matrix.trace_sub, Matrix.mul_assoc Cᴴ, Matrix.trace_mul_comm Cᴴ]
    congr 1
    rw [Matrix.mul_assoc θ C, hCC]
    simp only [Matrix.mul_sub, Matrix.mul_assoc]
  have hnn : 0 ≤ (Cᴴ * θ * C).trace.re := by
    have := (hθ.conjTranspose_mul_mul_same C).trace_nonneg
    exact (Complex.nonneg_iff.mp this).1
  unfold variance
  rw [hm1, hm2, hK2]
  have := congrArg Complex.re hdiff
  rw [Complex.sub_re] at this
  linarith

end Var

section Hs

variable {B E : Type} [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E]

lemma sum4_rev {α β γ δ : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (f : α → β → γ → δ → ℂ) :
    ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ d, ∑ c, ∑ b, ∑ a, f a b c d := by
  have step1 : ∀ a b, ∑ c, ∑ d, f a b c d = ∑ d, ∑ c, f a b c d := fun a b => Finset.sum_comm
  simp_rw [step1]
  have step2 : ∀ a, ∑ b, ∑ d, ∑ c, f a b c d = ∑ d, ∑ b, ∑ c, f a b c d :=
    fun a => Finset.sum_comm
  simp_rw [step2]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun d _ => ?_)
  have step3 : ∀ a, ∑ b, ∑ c, f a b c d = ∑ c, ∑ b, f a b c d := fun a => Finset.sum_comm
  simp_rw [step3]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  exact Finset.sum_comm

lemma hs_conj {k : ℕ} (V : Matrix E (Fin k) ℂ) (G : Op E) (Z : Matrix (Fin k) (Fin k) ℂ) :
    ∑ e, ∑ e', star ((Vᴴ * G * V) e e') * Z e e' =
      ∑ ε, ∑ ε', star (G ε ε') * (V * Z * Vᴴ) ε ε' := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, star_sum, star_mul', star_star,
    Finset.sum_mul, Finset.mul_sum]
  rw [sum4_rev]
  refine Finset.sum_congr rfl (fun d _ => Finset.sum_congr rfl (fun c _ =>
    Finset.sum_congr rfl (fun b _ => Finset.sum_congr rfl (fun a _ => by ring))))

lemma ubu_apply {k : ℕ} (U : Matrix B (Fin k) ℂ) (j j' : Fin k) (b b' : B) :
    (U * Matrix.single j j' (1 : ℂ) * Uᴴ) b b' = U b j * star (U b' j') := by
  simp [Matrix.mul_apply, Matrix.single_apply, Matrix.conjTranspose_apply, ite_and,
    Finset.sum_ite_eq, Finset.sum_ite_eq']

lemma hsAdj_shc {kB kE : ℕ} (UB : Matrix B (Fin kB) ℂ) (UE : Matrix E (Fin kE) ℂ) {J : SOp B E}
    (hJ : IsCLinear J) (Z : Matrix (Fin kE) (Fin kE) ℂ) :
    hsAdj (shc UB UE J) Z = UBᴴ * hsAdj J (UE * Z * UEᴴ) * UB := by
  ext j j'
  have hL : hsAdj (shc UB UE J) Z j j' =
      ∑ ε, ∑ ε', star (J (UB * Matrix.single j j' (1 : ℂ) * UBᴴ) ε ε') * (UE * Z * UEᴴ) ε ε' := by
    show (∑ e, ∑ e', star ((UEᴴ * J (UB * Matrix.single j j' (1 : ℂ) * UBᴴ) * UE) e e') * Z e e') = _
    exact hs_conj UE _ Z
  rw [hL]
  have hJexp : ∀ ε ε', J (UB * Matrix.single j j' (1 : ℂ) * UBᴴ) ε ε' =
      ∑ b, ∑ b', (UB b j * star (UB b' j')) * J (Matrix.single b b' 1) ε ε' := by
    intro ε ε'
    rw [expand_apply hJ]
    simp only [ubu_apply]
  simp_rw [hJexp, star_sum, star_mul', star_star, Finset.sum_mul]
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, hsAdj, Matrix.of_apply, Finset.sum_mul,
    Finset.mul_sum]
  rw [sum4_rev]
  refine Finset.sum_congr rfl (fun b' _ => Finset.sum_congr rfl (fun b _ => ?_))
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun ε _ => Finset.sum_congr rfl (fun ε' _ => ?_))
  ring

end Hs

section Final

variable {A B E : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype E]
  [DecidableEq E]

lemma ampR_herm {J : SOp B E} (hJ : IsAdjPres J) {R : Type} [Fintype R] [DecidableEq R]
    {Y : Op (R × B)} (hY : Y.IsHermitian) : (ampR J Y).IsHermitian := by
  apply Matrix.IsHermitian.ext
  rintro ⟨s, e⟩ ⟨s', e'⟩
  simp only [ampR, Matrix.of_apply]
  have hblk : (Matrix.of fun a a' => Y (s', a) (s, a'))ᴴ = Matrix.of fun a a' => Y (s, a) (s', a') := by
    ext a a'
    simp only [Matrix.conjTranspose_apply, Matrix.of_apply]
    exact hY.apply (s, a) (s', a')
  rw [← hblk, hJ, Matrix.conjTranspose_apply]

lemma sh_compr {M : SOp A E} {N : SOp A B} (hM : IsChannel M) (hN : IsChannel N) {kB kE : ℕ}
    {UB : Matrix B (Fin kB) ℂ} {UE : Matrix E (Fin kE) ℂ} (hUB : UBᴴ * UB = 1)
    (hUE : UEᴴ * UE = 1)
    (hUBr : LinearMap.range UB.mulVecLin = LinearMap.range (N 1).mulVecLin)
    (hUEr : LinearMap.range UE.mulVecLin = LinearMap.range (M 1).mulVecLin)
    (hsh : CompleteShadowing M N) : CompleteShadowing (compr UE M) (compr UB N) := by
  obtain ⟨J, hJlin, hJadj, hJM, hvar⟩ := hsh
  have pM : ∀ Z, UE * UEᴴ * M Z = M Z := fun Z => proj_left hUE (by rw [hUEr]; exact rng_all hM Z)
  have pMr : ∀ Z, M Z * (UE * UEᴴ) = M Z := fun Z => proj_right hUE
    (by rw [hUEr, ← adj_pres hM]; exact rng_all hM _)
  refine ⟨shc UB UE J, ⟨fun Y Z => ?_, fun c Y => ?_⟩, fun Y => ?_, fun X => ?_,
    fun r ρ Y hρ hY => ?_⟩
  · simp only [shc, Matrix.mul_add, Matrix.add_mul, hJlin.1]
  · simp only [shc, Matrix.mul_smul, Matrix.smul_mul, lin_smul hJlin]
  · have e : UB * Yᴴ * UBᴴ = (UB * Y * UBᴴ)ᴴ := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        Matrix.mul_assoc]
    simp only [shc]
    rw [e, hJadj, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  · rw [hsAdj_shc UB UE hJlin]
    have e : UE * compr UE M X * UEᴴ = M X := by
      simp only [compr]
      rw [show UE * (UEᴴ * M X * UE) * UEᴴ = UE * UEᴴ * M X * (UE * UEᴴ) by
        simp only [Matrix.mul_assoc], pM, pMr]
    rw [e, hJM]
    rfl
  · rw [ampR_compr, ampR_compr, ampR_shc]
    have hYt : (blk (Fin r) UB * Y * (blk (Fin r) UB)ᴴ).IsHermitian := by
      unfold Matrix.IsHermitian
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        hY.eq, Matrix.mul_assoc]
    have hMρ := cp_gen hM.2.1 _ ρ hρ.1
    rw [var_compr_eq (blk_iso hUB)]
    refine le_trans (var_compr_le (blk_iso hUE) hMρ (blk_proj pM ρ) (blk_projR pM ρ hMρ.1)
      (ampR_herm hJadj hYt)) ?_
    exact hvar r ρ _ hρ hYt

end Final

end S12W

open BenyOreshkov.AQEC (stinespringMap stinespringComp)

theorem solution {A B E : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E]
    (N : SOp A B) (M : SOp A E) (hN : IsChannel N) (hM : IsChannel M)
    (hsh : CompleteShadowing M N) {kB kE : ℕ} (UB : Matrix B (Fin kB) ℂ) (UE : Matrix E (Fin kE) ℂ)
    (hUB : UBᴴ * UB = 1) (hUE : UEᴴ * UE = 1)
    (hUBr : LinearMap.range UB.mulVecLin = LinearMap.range (N 1).mulVecLin)
    (hUEr : LinearMap.range UE.mulVecLin = LinearMap.range (M 1).mulVecLin) :
    IsChannel (fun X : Op A => UBᴴ * N X * UB) ∧ IsChannel (fun X : Op A => UEᴴ * M X * UE) ∧
    (UBᴴ * N 1 * UB).PosDef ∧ (UEᴴ * M 1 * UE).PosDef ∧
    CompleteShadowing (fun X : Op A => UEᴴ * M X * UE) (fun X : Op A => UBᴴ * N X * UB) ∧
    CRE M N := by
  have h1 := S12W.compr_channel hN hUB hUBr
  have h2 := S12W.compr_channel hM hUE hUEr
  have h3 := S12W.compr_pd hN hUB hUBr
  have h4 := S12W.compr_pd hM hUE hUEr
  have h5 := S12W.sh_compr hM hN hUB hUE hUBr hUEr hsh
  have hcbkm := theorem_S5 (S12W.compr UB N) (S12W.compr UE M) h1 h2 h3 h4 h5
  have hcre' := lemma_S2 (S12W.compr UE M) (S12W.compr UB N) h2 h1 h4 h3 hcbkm
  exact ⟨h1, h2, h3, h4, h5, S12W.cre_compr hM hN hUB hUE hUBr hUEr hcre'⟩
