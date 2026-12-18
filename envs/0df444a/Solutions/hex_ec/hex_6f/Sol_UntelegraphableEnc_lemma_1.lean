-- Prove2me | solution 1 for UntelegraphableEnc.lemma_1
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T00:09:44.686744+00:00
-- url     : https://prove2.me/submissions/319cfd5d-1719-477f-90da-024f936fb2b8

import Mathlib
import Definitions.hex_da.hex_8c.Def_UntelegraphableEnc_QECM

set_option autoImplicit false

noncomputable section

open Matrix UntelegraphableEnc
open scoped Kronecker ComplexOrder

namespace UL1Aux

lemma psd_factor {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) (hA : A.PosSemidef) :
    ∃ C : Matrix n n ℂ, A = Cᴴ * C := by
  have hs := hA.1.spectral_theorem
  set U := (hA.1.eigenvectorUnitary : Matrix n n ℂ) with hU
  refine ⟨diagonal (fun i => ((Real.sqrt (hA.1.eigenvalues i) : ℝ) : ℂ)) * Uᴴ, ?_⟩
  rw [conjTranspose_mul, conjTranspose_conjTranspose, diagonal_conjTranspose, Matrix.mul_assoc,
    ← Matrix.mul_assoc (diagonal _), diagonal_mul_diagonal]
  have hd : (fun i => star ((Real.sqrt (hA.1.eigenvalues i) : ℝ) : ℂ) *
      ((Real.sqrt (hA.1.eigenvalues i) : ℝ) : ℂ)) = (RCLike.ofReal ∘ hA.1.eigenvalues : n → ℂ) := by
    funext i
    simp only [Function.comp_apply, Complex.star_def, Complex.conj_ofReal]
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hA.eigenvalues_nonneg i)]
    rfl
  simp only [Pi.star_apply] at hd ⊢
  rw [hd]
  conv_lhs => rw [hs]
  rw [Unitary.conjStarAlgAut_apply, ← hU, Matrix.mul_assoc]
  rfl

end UL1Aux

namespace UL1Aux

variable {X Z ι : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z] [Fintype ι]

/-- A measure-and-prepare map. -/
def mpMap (P : ι → Matrix X X ℂ) (ω : ι → Matrix Z Z ℂ) : Matrix X X ℂ →ₗ[ℂ] Matrix Z Z ℂ where
  toFun τ := ∑ i, (P i * τ).trace • ω i
  map_add' a b := by
    simp only [Matrix.mul_add, Matrix.trace_add, add_smul, Finset.sum_add_distrib]
  map_smul' c a := by
    simp only [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, RingHom.id_apply, Finset.smul_sum,
      mul_smul]

lemma mpMap_apply (P : ι → Matrix X X ℂ) (ω : ι → Matrix Z Z ℂ) (τ : Matrix X X ℂ) :
    mpMap P ω τ = ∑ i, (P i * τ).trace • ω i := rfl

/-- The block matrix `B_i = (Tr P_i ρ^{ab})_{ab}`. -/
def Bmat {k : ℕ} (P : ι → Matrix X X ℂ) (ρ : Matrix (Fin k × X) (Fin k × X) ℂ) (i : ι) :
    Matrix (Fin k) (Fin k) ℂ :=
  fun a b => (P i * Matrix.of (fun x x' => ρ (a, x) (b, x'))).trace

lemma ampliate_mpMap {k : ℕ} (P : ι → Matrix X X ℂ) (ω : ι → Matrix Z Z ℂ)
    (ρ : Matrix (Fin k × X) (Fin k × X) ℂ) :
    ampliate k (mpMap P ω) ρ = ∑ i, Bmat P ρ i ⊗ₖ ω i := by
  ext p q
  show (∑ i, (P i * Matrix.of (fun x x' => ρ (p.1, x) (q.1, x'))).trace • ω i) p.2 q.2 = _
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.kroneckerMap_apply, Bmat]

lemma kron_psd {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (A : Matrix m m ℂ) (B : Matrix n n ℂ) (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (A ⊗ₖ B).PosSemidef := by
  obtain ⟨C, rfl⟩ := psd_factor A hA
  obtain ⟨D, rfl⟩ := psd_factor B hB
  rw [Matrix.mul_kronecker_mul, ← Matrix.conjTranspose_kronecker]
  exact Matrix.posSemidef_conjTranspose_mul_self _

lemma Bmat_psd {k : ℕ} (P : ι → Matrix X X ℂ) (ρ : Matrix (Fin k × X) (Fin k × X) ℂ) (i : ι)
    (hP : (P i).PosSemidef) (hρ : ρ.PosSemidef) : (Bmat P ρ i).PosSemidef := by
  obtain ⟨C, hC⟩ := psd_factor (P i) hP
  set V : X → Matrix (Fin k × X) (Fin k) ℂ := fun l => Matrix.of fun p j =>
    if p.1 = j then star (C l p.2) else 0 with hV
  have hVs : ∀ l (p : Fin k × X) (j : Fin k), star (V l p j) = if p.1 = j then C l p.2 else 0 := by
    intro l p j
    simp only [hV, Matrix.of_apply]
    split_ifs <;> simp
  have e1 : ∀ a b : Fin k, Bmat P ρ i a b =
      ∑ x' : X, ∑ x : X, ∑ l : X, star (C l x') * C l x * ρ (a, x) (b, x') := by
    intro a b
    simp only [Bmat, hC, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.of_apply, Finset.sum_mul]
  have e2 : ∀ a b : Fin k, (∑ l : X, (V l)ᴴ * ρ * V l) a b =
      ∑ x' : X, ∑ x : X, ∑ l : X, star (C l x') * C l x * ρ (a, x) (b, x') := by
    intro a b
    rw [Matrix.sum_apply]
    have hl : ∀ l : X, ((V l)ᴴ * ρ * V l) a b =
        ∑ x' : X, ∑ x : X, star (C l x') * C l x * ρ (a, x) (b, x') := by
      intro l
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single b (fun q1 _ hq1 => by
        apply Finset.sum_eq_zero; intro q2 _
        simp only [hV, Matrix.of_apply, if_neg hq1, mul_zero]) (by simp)]
      refine Finset.sum_congr rfl fun x' _ => ?_
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single a (fun p1 _ hp1 => by
        apply Finset.sum_eq_zero; intro p2 _
        rw [Matrix.conjTranspose_apply, hVs, if_neg hp1, zero_mul]) (by simp)]
      simp only [Matrix.conjTranspose_apply, if_true, hV, Matrix.of_apply, Finset.sum_mul, star_star]
      refine Finset.sum_congr rfl fun x _ => ?_
      ring
    simp only [hl]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x' _ => ?_
    rw [Finset.sum_comm]
  have key : Bmat P ρ i = ∑ l : X, (V l)ᴴ * ρ * V l := by
    ext a b
    rw [e1, e2]
  rw [key]
  exact Matrix.posSemidef_sum _ fun l _ => hρ.conjTranspose_mul_mul_same _

end UL1Aux

namespace UL1Aux

variable {X Z ι : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z] [Fintype ι]

lemma mpMap_CP (P : ι → Matrix X X ℂ) (ω : ι → Matrix Z Z ℂ) (hP : ∀ i, (P i).PosSemidef)
    (hω : ∀ i, (ω i).PosSemidef) : IsCompletelyPositive (mpMap P ω) := by
  intro k ρ hρ
  rw [ampliate_mpMap]
  exact Matrix.posSemidef_sum _ fun i _ => kron_psd _ _ (Bmat_psd P ρ i (hP i) hρ) (hω i)

lemma mpMap_TP (P : ι → Matrix X X ℂ) (ω : ι → Matrix Z Z ℂ) (hP : ∑ i, P i = 1)
    (hω : ∀ i, (ω i).trace = 1) : IsTracePreserving (mpMap P ω) := by
  intro τ
  rw [mpMap_apply, Matrix.trace_sum]
  simp only [Matrix.trace_smul, hω, smul_eq_mul, mul_one]
  rw [← Matrix.trace_sum, ← Finset.sum_mul, hP, Matrix.one_mul]

/-- Spectral decomposition into rank-one projectors. -/
lemma spectral_sum {n : Type} [Fintype n] [DecidableEq n] (B : Matrix n n ℂ) (hB : B.IsHermitian) :
    B = ∑ j, ((hB.eigenvalues j : ℝ) : ℂ) •
      vecMulVec (fun a => (hB.eigenvectorUnitary : Matrix n n ℂ) a j)
        (star (fun a => (hB.eigenvectorUnitary : Matrix n n ℂ) a j)) := by
  conv_lhs => rw [hB.spectral_theorem]
  rw [Unitary.conjStarAlgAut_apply]
  ext a b
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, Function.comp_apply, Matrix.sum_apply,
    Matrix.smul_apply, vecMulVec_apply, Pi.star_apply, smul_eq_mul, Matrix.star_apply,
    mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_right_comm, mul_comm]
  rfl

lemma unit_col {n : Type} [Fintype n] [DecidableEq n] (U : Matrix.unitaryGroup n ℂ) (j : n) :
    ∑ a, ‖(U : Matrix n n ℂ) a j‖ ^ 2 = 1 := by
  have h := congrFun (congrFun (Matrix.UnitaryGroup.star_mul_self U) j) j
  simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply_eq] at h
  have : ∑ a, ((‖(U : Matrix n n ℂ) a j‖ ^ 2 : ℝ) : ℂ) = 1 := by
    rw [← h]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Complex.ofReal_pow, ← Complex.mul_conj', mul_comm]
    rfl
  exact_mod_cast this

end UL1Aux

namespace UL1Aux

variable {X Z ι : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z] [Fintype ι]

lemma sum_kron {m n κ : Type} [Fintype κ] (A : κ → Matrix m m ℂ) (B : Matrix n n ℂ) :
    (∑ j, A j) ⊗ₖ B = ∑ j, (A j ⊗ₖ B) := by
  ext p q
  simp only [Matrix.kroneckerMap_apply, Matrix.sum_apply, Finset.sum_mul]

lemma sum_trace_Bmat {k : ℕ} (P : ι → Matrix X X ℂ) (hsum : ∑ i, P i = 1)
    (ρ : Matrix (Fin k × X) (Fin k × X) ℂ) : ∑ i, (Bmat P ρ i).trace = ρ.trace := by
  simp only [Bmat, Matrix.trace, Matrix.diag]
  rw [Finset.sum_comm]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  have : ∑ i, (P i * Matrix.of (fun x x' => ρ (a, x) (a, x'))).trace =
      ((∑ i, P i) * Matrix.of (fun x x' => ρ (a, x) (a, x'))).trace := by
    rw [Finset.sum_mul, Matrix.trace_sum]
  simp only [Matrix.trace, Matrix.diag] at this
  rw [this, hsum, Matrix.one_mul]
  rfl

lemma mpMap_EB (P : ι → Matrix X X ℂ) (φ : ι → Z → ℂ) (hP : ∀ i, (P i).PosSemidef)
    (hsum : ∑ i, P i = 1) (hφ : ∀ i, ∑ j, ‖φ i j‖ ^ 2 = 1) :
    IsEntanglementBreaking (mpMap P (fun i => vecMulVec (φ i) (star (φ i)))) := by
  intro k ρ hρ
  rw [ampliate_mpMap]
  have hB : ∀ i, (Bmat P ρ i).PosSemidef := fun i => Bmat_psd P ρ i (hP i) hρ.1
  refine ⟨ι × Fin k, inferInstance, fun q => (hB q.1).1.eigenvalues q.2,
    fun q => fun a => ((hB q.1).1.eigenvectorUnitary : Matrix (Fin k) (Fin k) ℂ) a q.2,
    fun q => φ q.1, fun q => (hB q.1).eigenvalues_nonneg q.2, ?_, fun q => unit_col _ q.2,
    fun q => hφ q.1, ?_⟩
  · have htr : ∀ i, (Bmat P ρ i).trace = ∑ j, (((hB i).1.eigenvalues j : ℝ) : ℂ) :=
      fun i => (hB i).1.trace_eq_sum_eigenvalues
    have h1 := sum_trace_Bmat P hsum ρ
    rw [hρ.2] at h1
    simp only [htr] at h1
    rw [Fintype.sum_prod_type]
    exact_mod_cast h1
  · rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    conv_lhs => rw [spectral_sum (Bmat P ρ i) (hB i).1]
    rw [sum_kron]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.smul_kronecker]

end UL1Aux

namespace UL1Aux

variable {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]

/-- Linear maps agreeing on matrix units are equal. -/
lemma lin_ext_single (Φ Ψ : Matrix X X ℂ →ₗ[ℂ] Matrix Z Z ℂ)
    (h : ∀ x x', Φ (Matrix.single x x' 1) = Ψ (Matrix.single x x' 1)) (τ : Matrix X X ℂ) :
    Φ τ = Ψ τ := by
  rw [Matrix.matrix_eq_sum_single τ]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun x' _ => ?_
  have e : Matrix.single x x' (τ x x') = τ x x' • Matrix.single x x' (1 : ℂ) := by
    rw [Matrix.smul_single, smul_eq_mul, mul_one]
  rw [e, map_smul, map_smul, h]

/-- The measure-and-prepare form of an entanglement-breaking channel (Choi argument). -/
lemma eb_form (Φ : Matrix X X ℂ →ₗ[ℂ] Matrix Z Z ℂ) (hTP : IsTracePreserving Φ)
    (hEB : IsEntanglementBreaking Φ) :
    ∃ (ι : Type) (_ : Fintype ι) (P : ι → Matrix X X ℂ) (φ : ι → Z → ℂ),
      (∀ i, (P i).PosSemidef) ∧ ∑ i, P i = 1 ∧ (∀ i, ∑ j, ‖φ i j‖ ^ 2 = 1) ∧
      ∀ τ, Φ τ = mpMap P (fun i => vecMulVec (φ i) (star (φ i))) τ := by
  classical
  by_cases hX : IsEmpty X
  · refine ⟨Empty, inferInstance, fun i => i.elim, fun i => i.elim, fun i => i.elim,
      Subsingleton.elim _ _, fun i => i.elim, fun τ => ?_⟩
    have : τ = 0 := Subsingleton.elim _ _
    rw [this, map_zero, map_zero]
  rw [not_isEmpty_iff] at hX
  set d := Fintype.card X with hd
  have hd0 : 0 < d := Fintype.card_pos
  set e := Fintype.equivFin X with he
  set c : ℂ := (((Real.sqrt d)⁻¹ : ℝ) : ℂ) with hc
  set Ω : Fin d × X → ℂ := fun p => if p.1 = e p.2 then c else 0 with hΩ
  have hcc' : c * starRingEnd ℂ c = (d : ℂ)⁻¹ := by
    rw [hc, Complex.conj_ofReal, ← Complex.ofReal_mul, ← mul_inv,
      Real.mul_self_sqrt (Nat.cast_nonneg d)]
    push_cast; rfl
  have hcc : c * star c = (d : ℂ)⁻¹ := hcc'
  have hden : IsDensity (vecMulVec Ω (star Ω)) := by
    refine ⟨Matrix.posSemidef_vecMulVec_self_star Ω, ?_⟩
    simp only [Matrix.trace, Matrix.diag, vecMulVec_apply, Pi.star_apply, Fintype.sum_prod_type, hΩ]
    rw [Finset.sum_comm]
    have : ∀ x : X, ∑ a : Fin d, (if a = e x then c else 0) * star (if a = e x then c else 0) =
        (d : ℂ)⁻¹ := by
      intro x
      rw [Finset.sum_eq_single (e x) (fun a _ ha => by simp [ha]) (by simp)]
      simp [hcc, hcc']
    simp only [this, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← hd]
    field_simp
  obtain ⟨ι, hι, p, ψ, φ, hp0, hp1, hψ, hφ, hsep⟩ := hEB d _ hden
  -- matrix units
  have hunit : ∀ (x x' : X) (z z' : Z), Φ (Matrix.single x x' 1) z z' =
      ∑ i, (d : ℂ) * (p i : ℂ) * (ψ i (e x) * star (ψ i (e x'))) * (φ i z * star (φ i z')) := by
    intro x x' z z'
    have h1 := congrFun (congrFun hsep (e x, z)) (e x', z')
    simp only [ampliate] at h1
    have hblock : (fun y y' => vecMulVec Ω (star Ω) (e x, y) (e x', y')) =
        (d : ℂ)⁻¹ • Matrix.single x x' (1 : ℂ) := by
      funext y y'
      simp only [vecMulVec_apply, Pi.star_apply, hΩ, Matrix.smul_apply, Matrix.single_apply,
        smul_eq_mul, EmbeddingLike.apply_eq_iff_eq]
      by_cases h1 : x = y <;> by_cases h2 : x' = y' <;> simp [h1, h2, hcc, hcc']
    rw [hblock, map_smul] at h1
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply, Matrix.kroneckerMap_apply,
      vecMulVec_apply, Pi.star_apply] at h1
    have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd0.ne'
    calc Φ (Matrix.single x x' 1) z z' = (d : ℂ) * ((d : ℂ)⁻¹ * Φ (Matrix.single x x' 1) z z') := by
          field_simp
      _ = _ := by
          rw [h1, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          ring
  set v : ι → X → ℂ := fun i x => ψ i (e x) with hv
  refine ⟨ι, hι, fun i => (((d : ℝ) * p i : ℝ) : ℂ) • vecMulVec (star (v i)) (v i), φ, ?_, ?_, hφ, ?_⟩
  · intro i
    have hpsd := Matrix.posSemidef_vecMulVec_self_star (star (v i))
    rw [star_star] at hpsd
    refine hpsd.smul ?_
    exact_mod_cast mul_nonneg (Nat.cast_nonneg d) (hp0 i)
  · ext x' x
    have htp := hTP (Matrix.single x x' 1)
    simp only [Matrix.trace, Matrix.diag, hunit] at htp
    rw [Finset.sum_comm] at htp
    simp only [← Finset.mul_sum] at htp
    have hφ' : ∀ i, ∑ z, φ i z * star (φ i z) = 1 := by
      intro i
      have : ∑ z, ((‖φ i z‖ ^ 2 : ℝ) : ℂ) = 1 := by exact_mod_cast hφ i
      rw [← this]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [Complex.ofReal_pow, ← Complex.mul_conj']
      rfl
    simp only [hφ', mul_one] at htp
    simp only [Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply, Pi.star_apply, smul_eq_mul,
      Matrix.one_apply, hv]
    rw [eq_comm] at htp
    have hs : (∑ y, Matrix.single x x' (1 : ℂ) y y) = if x' = x then 1 else 0 := by
      simp only [Matrix.single_apply]
      by_cases h : x = x'
      · subst h; simp
      · rw [if_neg (Ne.symm h)]
        exact Finset.sum_eq_zero fun y _ => if_neg (fun hh => h (hh.1.trans hh.2.symm))
    rw [hs] at htp
    rw [htp]
    refine Finset.sum_congr rfl fun i _ => ?_
    push_cast
    ring
  · intro τ
    apply lin_ext_single
    intro x x'
    ext z z'
    rw [hunit, mpMap_apply]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, vecMulVec_apply, Pi.star_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    have htr : (((((d : ℝ) * p i : ℝ) : ℂ) • vecMulVec (star (v i)) (v i)) *
        Matrix.single x x' (1 : ℂ)).trace = (d : ℂ) * (p i : ℂ) * (v i x * star (v i x')) := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.smul_apply, vecMulVec_apply,
        Pi.star_apply, Matrix.single_apply, smul_eq_mul]
      rw [Finset.sum_eq_single x' (fun y _ hy => Finset.sum_eq_zero fun w _ => by
        simp [Ne.symm hy]) (by simp)]
      rw [Finset.sum_eq_single x (fun w _ hw => by simp [Ne.symm hw]) (by simp)]
      simp only [and_self, if_true, mul_one]
      push_cast
      ring
    rw [htr]

end UL1Aux

namespace UL1Aux

/-- `tensorPow 1` is a reindexing. -/
lemma tensorPow_one {Y : Type} (A : Matrix Y Y ℂ) :
    tensorPow 1 A = A.submatrix (Equiv.funUnique (Fin 1) Y) (Equiv.funUnique (Fin 1) Y) := by
  ext x y
  simp [tensorPow]

/-- `piKron` over one factor is a reindexing. -/
lemma piKron_one {κ : Fin 1 → Type} [∀ i, Fintype (κ i)] (A : (i : Fin 1) → Matrix (κ i) (κ i) ℂ) :
    piKron A = (A 0).submatrix (Equiv.piUnique κ) (Equiv.piUnique κ) := by
  ext x y
  simp [piKron]

lemma trace_submatrix_equiv {m n : Type} [Fintype m] [Fintype n] (A : Matrix n n ℂ) (e : m ≃ n) :
    (A.submatrix e e).trace = A.trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.submatrix_apply]
  exact e.sum_comp (fun i => A i i)

lemma trace_mul_psd_nonneg {n : Type} [Fintype n] [DecidableEq n] (R ω : Matrix n n ℂ)
    (hR : R.PosSemidef) (hω : ω.PosSemidef) : 0 ≤ (R * ω).trace := by
  obtain ⟨C, rfl⟩ := psd_factor ω hω
  rw [← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc]
  exact (hR.mul_mul_conjTranspose_same C).trace_nonneg

lemma re_trace_mul_psd {n : Type} [Fintype n] [DecidableEq n] (R ω : Matrix n n ℂ)
    (hR : R.PosSemidef) (hω : ω.PosSemidef) (z : ℂ) :
    (z * (R * ω).trace).re = z.re * ((R * ω).trace).re := by
  have h := trace_mul_psd_nonneg R ω hR hω
  have him : ((R * ω).trace).im = 0 := (Complex.nonneg_iff.mp h).2.symm
  rw [Complex.mul_re, him, mul_zero, sub_zero]

end UL1Aux

namespace UL1Aux

lemma submatrix_sum {m n κ : Type} (s : Finset κ) (A : κ → Matrix n n ℂ) (e : m → n) :
    (∑ i ∈ s, A i).submatrix e e = ∑ i ∈ s, (A i).submatrix e e := by
  ext a b
  simp only [Matrix.submatrix_apply, Matrix.sum_apply]

lemma trace_reindex {Y : Type} [Fintype Y] [DecidableEq Y] (P : Matrix (Fin 1 → Y) (Fin 1 → Y) ℂ)
    (σ : Matrix Y Y ℂ) :
    (P * tensorPow 1 σ).trace =
      ((P.submatrix (Equiv.funUnique (Fin 1) Y).symm (Equiv.funUnique (Fin 1) Y).symm) * σ).trace := by
  rw [tensorPow_one]
  rw [← trace_submatrix_equiv ((P.submatrix (Equiv.funUnique (Fin 1) Y).symm
    (Equiv.funUnique (Fin 1) Y).symm) * σ) (Equiv.funUnique (Fin 1) Y)]
  rw [← Matrix.submatrix_mul_equiv _ _ _ (Equiv.funUnique (Fin 1) Y) _, Matrix.submatrix_submatrix,
    Equiv.symm_comp_self, Matrix.submatrix_id_id]

/-- The cloning probability of an attack whose map is measure-and-prepare. -/
lemma formula (Q : QECM) (N : ℕ) (F : ChannelClass) (A : AttackData Q 1 1)
    (hA : IsCloningAttack N F A) {ι : Type} [Fintype ι]
    (P : ι → Matrix (Fin 1 → Q.ι) (Fin 1 → Q.ι) ℂ) (ω : ι → Matrix (RecvSpace A.b) (RecvSpace A.b) ℂ)
    (hP : ∀ i, (P i).PosSemidef) (hPs : ∑ i, P i = 1) (hω : ∀ i, (ω i).PosSemidef)
    (hωt : ∀ i, (ω i).trace = 1) (hΦ : ∀ τ, A.Φ τ = mpMap P ω τ) :
    ∃ (ℓ : ℕ) (p : Fin ℓ → Q.K → Q.M → ℝ) (Px : Fin ℓ → Matrix Q.ι Q.ι ℂ),
      (∀ x k, (∀ m ∈ A.M0, 0 ≤ p x k m) ∧ ∑ m ∈ A.M0, p x k m = 1) ∧
      (∀ x m, Measurable fun k => p x k m) ∧ IsPOVM Px ∧
      cloningProb A = ∫ k, (N : ℝ)⁻¹ * ∑ m ∈ A.M0, ∑ x, p x k m * ((Px x * Q.σ k m).trace).re ∂Q.π := by
  classical
  obtain ⟨hcard, hpovm, hmeas, _, _⟩ := hA
  set eι := Fintype.equivFin ι with heι
  set eX := Equiv.funUnique (Fin 1) Q.ι with heX
  set R : Q.K → Q.M → Matrix (RecvSpace A.b) (RecvSpace A.b) ℂ :=
    fun k m => piKron (fun i => A.P i k m) with hR
  have hRpsd : ∀ k, ∀ m ∈ A.M0, (R k m).PosSemidef := by
    intro k m hm
    simp only [hR, piKron_one]
    exact ((hpovm 0 k).1 m hm).submatrix _
  have hRsum : ∀ k, ∑ m ∈ A.M0, R k m = 1 := by
    intro k
    simp only [hR, piKron_one]
    rw [← submatrix_sum, (hpovm 0 k).2, Matrix.submatrix_one_equiv]
  refine ⟨Fintype.card ι, fun x k m => if m ∈ A.M0 then ((R k m * ω (eι.symm x)).trace).re else 0,
    fun x => (P (eι.symm x)).submatrix eX.symm eX.symm, ?_, ?_, ?_, ?_⟩
  · intro x k
    constructor
    · intro m hm
      simp only [if_pos hm]
      exact (Complex.nonneg_iff.mp (trace_mul_psd_nonneg _ _ (hRpsd k m hm) (hω _))).1
    · rw [Finset.sum_congr rfl (fun m hm => if_pos hm), ← Complex.re_sum, ← Matrix.trace_sum,
        ← Finset.sum_mul, hRsum k, Matrix.one_mul, hωt, Complex.one_re]
  · intro x m
    by_cases hm : m ∈ A.M0
    · simp only [if_pos hm]
      apply Complex.measurable_re.comp
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, hR, piKron]
      refine Finset.measurable_sum _ fun y _ => Finset.measurable_sum _ fun y' _ => ?_
      refine Measurable.mul_const ?_ _
      exact Finset.measurable_prod _ fun i _ => hmeas i m hm _ _
    · simp only [if_neg hm]
      exact measurable_const
  · refine ⟨fun x => (hP _).submatrix _, ?_⟩
    rw [← submatrix_sum, show (∑ x, P (eι.symm x)) = ∑ i, P i from eι.symm.sum_comp (fun i => P i),
      hPs, Matrix.submatrix_one_equiv]
  · unfold cloningProb
    rw [hcard]
    congr 1
    funext k
    congr 1
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [hΦ, mpMap_apply, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
    rw [← eι.symm.sum_comp]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
      re_trace_mul_psd _ _ (hRpsd k m hm) (hω _)]
    simp only [if_pos hm]
    rw [mul_comm, trace_reindex]

end UL1Aux

namespace UL1Aux

/-- The standard measurement attack of Lemma 1. -/
def mkAttack (Q : QECM) (ℓ : ℕ) (M0 : Finset Q.M) (p : Fin ℓ → Q.K → Q.M → ℝ)
    (Px : Fin ℓ → Matrix Q.ι Q.ι ℂ) : AttackData Q 1 1 where
  b := fun _ => ℓ
  M0 := M0
  P := fun _ k m => Matrix.diagonal (fun z => ((p z k m : ℝ) : ℂ))
  Φ := mpMap (fun y : RecvSpace (fun _ : Fin 1 => ℓ) =>
      (Px (y 0)).submatrix (Equiv.funUnique (Fin 1) Q.ι) (Equiv.funUnique (Fin 1) Q.ι))
    (fun y => piKron (fun i => ((1 : Matrix.unitaryGroup (Fin ℓ) ℂ) : Matrix (Fin ℓ) (Fin ℓ) ℂ) *
      Matrix.single (y i) (y i) 1 * star ((1 : Matrix.unitaryGroup (Fin ℓ) ℂ) : Matrix (Fin ℓ) (Fin ℓ) ℂ)))

lemma omega_eq {ℓ : ℕ} (y : RecvSpace (fun _ : Fin 1 => ℓ)) :
    piKron (fun i => ((1 : Matrix.unitaryGroup (Fin ℓ) ℂ) : Matrix (Fin ℓ) (Fin ℓ) ℂ) *
      Matrix.single (y i) (y i) 1 * star ((1 : Matrix.unitaryGroup (Fin ℓ) ℂ) : Matrix (Fin ℓ) (Fin ℓ) ℂ)) =
      vecMulVec (Pi.single y 1) (star (Pi.single y 1)) := by
  ext u v
  simp only [piKron, Fin.prod_univ_one, OneMemClass.coe_one, Matrix.one_mul, star_one, Matrix.mul_one,
    Matrix.single_apply, vecMulVec_apply, Pi.star_apply, Pi.single_apply]
  have hu : (y 0 = u 0) ↔ (u = y) := by
    constructor
    · intro h; funext i; fin_cases i; exact h.symm
    · intro h; rw [h]
  have hv : (y 0 = v 0) ↔ (v = y) := by
    constructor
    · intro h; funext i; fin_cases i; exact h.symm
    · intro h; rw [h]
  by_cases h1 : u = y <;> by_cases h2 : v = y <;> simp [h1, h2, hu, hv]

lemma omega_psd {ℓ : ℕ} (y : RecvSpace (fun _ : Fin 1 => ℓ)) :
    (vecMulVec (Pi.single y (1 : ℂ)) (star (Pi.single y 1))).PosSemidef :=
  Matrix.posSemidef_vecMulVec_self_star _

lemma omega_trace {ℓ : ℕ} (y : RecvSpace (fun _ : Fin 1 => ℓ)) :
    (vecMulVec (Pi.single y (1 : ℂ)) (star (Pi.single y 1))).trace = 1 := by
  simp only [Matrix.trace, Matrix.diag, vecMulVec_apply, Pi.star_apply, Pi.single_apply]
  rw [Finset.sum_eq_single y (fun b _ hb => by simp [hb]) (by simp)]
  simp

lemma unit_single {ℓ : ℕ} (y : RecvSpace (fun _ : Fin 1 => ℓ)) :
    ∑ j, ‖(Pi.single y (1 : ℂ) : RecvSpace (fun _ : Fin 1 => ℓ) → ℂ) j‖ ^ 2 = 1 := by
  rw [Finset.sum_eq_single y (fun b _ hb => by simp [Pi.single_apply, hb]) (by simp)]
  simp

end UL1Aux

namespace UL1Aux

lemma mk_props (Q : QECM) (N ℓ : ℕ) (M0 : Finset Q.M) (p : Fin ℓ → Q.K → Q.M → ℝ)
    (Px : Fin ℓ → Matrix Q.ι Q.ι ℂ) (hcard : M0.card = N)
    (hp : ∀ x k, (∀ m ∈ M0, 0 ≤ p x k m) ∧ ∑ m ∈ M0, p x k m = 1)
    (hpm : ∀ x m, Measurable fun k => p x k m) (hPx : IsPOVM Px) :
    IsCloningAttack N measChannels (mkAttack Q ℓ M0 p Px) ∧
      IsCloningAttack N ebChannels (mkAttack Q ℓ M0 p Px) ∧
      (mkAttack Q ℓ M0 p Px).M0 = M0 ∧
      cloningProb (mkAttack Q ℓ M0 p Px) =
        ∫ k, (N : ℝ)⁻¹ * ∑ m ∈ M0, ∑ x, p x k m * ((Px x * Q.σ k m).trace).re ∂Q.π := by
  classical
  set eX := Equiv.funUnique (Fin 1) Q.ι with heX
  set e1 := Equiv.funUnique (Fin 1) (Fin ℓ) with he1
  have hPOVMOn : ∀ (i : Fin 1) k, IsPOVMOn M0
      (fun m => Matrix.diagonal (fun z => ((p z k m : ℝ) : ℂ))) := by
    intro i k
    refine ⟨fun m hm => ?_, ?_⟩
    · rw [Matrix.posSemidef_diagonal_iff]
      intro z
      exact_mod_cast (hp z k).1 m hm
    · ext a c
      rw [Matrix.sum_apply]
      simp only [Matrix.diagonal_apply, Matrix.one_apply]
      by_cases hac : a = c
      · subst hac
        simp only [if_true]
        exact_mod_cast (hp a k).2
      · simp [hac]
  have hmeasP : ∀ (i : Fin 1), ∀ m ∈ M0, ∀ a c,
      Measurable fun k => Matrix.diagonal (fun z => ((p z k m : ℝ) : ℂ)) a c := by
    intro i m _ a c
    simp only [Matrix.diagonal_apply]
    by_cases hac : a = c
    · simp only [if_pos hac]
      exact Complex.measurable_ofReal.comp (hpm a m)
    · simp only [if_neg hac]
      exact measurable_const
  have hPtil : IsPOVM (fun y : RecvSpace (fun _ : Fin 1 => ℓ) => (Px (y 0)).submatrix eX eX) := by
    refine ⟨fun y => (hPx.1 _).submatrix _, ?_⟩
    rw [← submatrix_sum]
    have : ∑ y : RecvSpace (fun _ : Fin 1 => ℓ), Px (y 0) = ∑ z, Px z :=
      e1.sum_comp (fun z => Px z)
    rw [this, hPx.2, Matrix.submatrix_one_equiv]
  have hωeq := fun y => omega_eq (ℓ := ℓ) y
  have hch : IsChannel (mkAttack Q ℓ M0 p Px).Φ := by
    refine ⟨?_, ?_⟩
    · apply mpMap_CP _ _ hPtil.1
      intro y
      rw [hωeq]
      exact omega_psd y
    · apply mpMap_TP _ _ hPtil.2
      intro y
      rw [hωeq]
      exact omega_trace y
  have hEB : IsEntanglementBreaking (mkAttack Q ℓ M0 p Px).Φ := by
    show IsEntanglementBreaking (mpMap _ _)
    have : (fun y : RecvSpace (fun _ : Fin 1 => ℓ) => piKron (fun i =>
        ((1 : Matrix.unitaryGroup (Fin ℓ) ℂ) : Matrix (Fin ℓ) (Fin ℓ) ℂ) *
        Matrix.single (y i) (y i) 1 * star ((1 : Matrix.unitaryGroup (Fin ℓ) ℂ) :
          Matrix (Fin ℓ) (Fin ℓ) ℂ))) =
        fun y => vecMulVec (Pi.single y 1) (star (Pi.single y 1)) := funext hωeq
    rw [this]
    exact mpMap_EB _ _ hPtil.1 hPtil.2 unit_single
  refine ⟨⟨hcard, hPOVMOn, hmeasP, hch, ⟨_, fun _ => 1, hPtil, fun ρ => rfl⟩⟩,
    ⟨hcard, hPOVMOn, hmeasP, hch, hEB⟩, rfl, ?_⟩
  unfold cloningProb
  show ∫ k, ((M0.card : ℝ)⁻¹ * ∑ m ∈ M0, ((piKron (fun i : Fin 1 => Matrix.diagonal
    (fun z : Fin ℓ => ((p z k m : ℝ) : ℂ))) * (mpMap (fun y : RecvSpace (fun _ : Fin 1 => ℓ) =>
      (Px (y 0)).submatrix eX eX) (fun y => piKron (fun i =>
        ((1 : Matrix.unitaryGroup (Fin ℓ) ℂ) : Matrix (Fin ℓ) (Fin ℓ) ℂ) *
        Matrix.single (y i) (y i) 1 * star ((1 : Matrix.unitaryGroup (Fin ℓ) ℂ) :
          Matrix (Fin ℓ) (Fin ℓ) ℂ))) (tensorPow 1 (Q.σ k m)))).trace).re) ∂Q.π = _
  rw [hcard]
  congr 1
  funext k
  congr 1
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [mpMap_apply, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
  rw [← e1.sum_comp]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, hωeq]
  have htr : (piKron (fun i : Fin 1 => Matrix.diagonal (fun z : Fin ℓ => ((p z k m : ℝ) : ℂ))) *
      vecMulVec (Pi.single y (1 : ℂ)) (star (Pi.single y 1))).trace = ((p (e1 y) k m : ℝ) : ℂ) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, vecMulVec_apply, Pi.star_apply,
      Pi.single_apply]
    rw [Finset.sum_eq_single y (fun b _ hb => Finset.sum_eq_zero fun c _ => by simp [hb])
      (by simp)]
    rw [Finset.sum_eq_single y (fun b _ hb => by simp [hb]) (by simp)]
    simp only [if_true, star_one, mul_one, piKron, Fin.prod_univ_one, Matrix.diagonal_apply_eq]
    rfl
  rw [htr, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, mul_comm]
  congr 2
  rw [trace_reindex]
  simp only [Matrix.submatrix_submatrix, Equiv.self_comp_symm, Matrix.submatrix_id_id]
  rfl

end UL1Aux

namespace UL1Aux

lemma trace_vecMulVec_unit {Z : Type} [Fintype Z] (φ : Z → ℂ) (hφ : ∑ j, ‖φ j‖ ^ 2 = 1) :
    (vecMulVec φ (star φ)).trace = 1 := by
  simp only [Matrix.trace, Matrix.diag, vecMulVec_apply, Pi.star_apply]
  have : ∑ j, ((‖φ j‖ ^ 2 : ℝ) : ℂ) = 1 := by exact_mod_cast hφ
  rw [← this]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.ofReal_pow, ← Complex.mul_conj']
  rfl

lemma meas_omega {s : ℕ} (hs : s = 1) (b : Fin s → ℕ) (W : (i : Fin s) → Matrix.unitaryGroup (Fin (b i)) ℂ)
    (x : RecvSpace b) :
    (piKron (fun i => (W i : Matrix (Fin (b i)) (Fin (b i)) ℂ) * Matrix.single (x i) (x i) 1 *
      star (W i : Matrix (Fin (b i)) (Fin (b i)) ℂ))).PosSemidef ∧
    (piKron (fun i => (W i : Matrix (Fin (b i)) (Fin (b i)) ℂ) * Matrix.single (x i) (x i) 1 *
      star (W i : Matrix (Fin (b i)) (Fin (b i)) ℂ))).trace = 1 := by
  subst hs
  rw [piKron_one]
  set U := (W 0 : Matrix (Fin (b 0)) (Fin (b 0)) ℂ) with hU
  have hE : (Matrix.single (x 0) (x 0) (1 : ℂ)).PosSemidef := by
    have : Matrix.single (x 0) (x 0) (1 : ℂ) = vecMulVec (Pi.single (x 0) 1) (star (Pi.single (x 0) 1)) := by
      ext u v
      simp only [Matrix.single_apply, vecMulVec_apply, Pi.star_apply, Pi.single_apply]
      rcases eq_or_ne (x 0) u with h1 | h1 <;> rcases eq_or_ne (x 0) v with h2 | h2
      · subst h1; subst h2; simp
      · subst h1; simp [h2, Ne.symm h2]
      · subst h2; simp [h1, Ne.symm h1]
      · simp [h1, h2, Ne.symm h1, Ne.symm h2]
    rw [this]
    exact Matrix.posSemidef_vecMulVec_self_star _
  constructor
  · refine Matrix.PosSemidef.submatrix ?_ _
    rw [Matrix.star_eq_conjTranspose]
    exact hE.mul_mul_conjTranspose_same U
  · rw [trace_submatrix_equiv, Matrix.trace_mul_comm, ← Matrix.mul_assoc]
    have hu : star U * U = 1 := Matrix.UnitaryGroup.star_mul_self (W 0)
    rw [hu, Matrix.one_mul]
    simp [Matrix.trace, Matrix.single_apply]

end UL1Aux

open UL1Aux in
theorem solution (Q : QECM) (hQ : IsQECM Q) :
    (∀ (N : ℕ) (A : AttackData Q 1 1), IsCloningAttack N ebChannels A →
      ∃ (ℓ : ℕ) (p : Fin ℓ → Q.K → Q.M → ℝ) (Px : Fin ℓ → Matrix Q.ι Q.ι ℂ),
        (∀ x k, (∀ m ∈ A.M0, 0 ≤ p x k m) ∧ ∑ m ∈ A.M0, p x k m = 1) ∧
        (∀ x m, Measurable fun k => p x k m) ∧ IsPOVM Px ∧
        cloningProb A = ∫ k, (N : ℝ)⁻¹ * ∑ m ∈ A.M0, ∑ x, p x k m * ((Px x * Q.σ k m).trace).re ∂Q.π) ∧
    (∀ (N ℓ : ℕ) (M0 : Finset Q.M) (p : Fin ℓ → Q.K → Q.M → ℝ) (Px : Fin ℓ → Matrix Q.ι Q.ι ℂ),
      M0.card = N → (∀ x k, (∀ m ∈ M0, 0 ≤ p x k m) ∧ ∑ m ∈ M0, p x k m = 1) →
      (∀ x m, Measurable fun k => p x k m) → IsPOVM Px →
      ∃ A : AttackData Q 1 1, IsCloningAttack N measChannels A ∧ A.M0 = M0 ∧
        cloningProb A = ∫ k, (N : ℝ)⁻¹ * ∑ m ∈ M0, ∑ x, p x k m * ((Px x * Q.σ k m).trace).re ∂Q.π) ∧
    (∀ N : ℕ, cloningValue Q N 1 1 ebChannels = cloningValue Q N 1 1 measChannels) := by
  have part1 : ∀ (N : ℕ) (A : AttackData Q 1 1), IsCloningAttack N ebChannels A →
      ∃ (ℓ : ℕ) (p : Fin ℓ → Q.K → Q.M → ℝ) (Px : Fin ℓ → Matrix Q.ι Q.ι ℂ),
        (∀ x k, (∀ m ∈ A.M0, 0 ≤ p x k m) ∧ ∑ m ∈ A.M0, p x k m = 1) ∧
        (∀ x m, Measurable fun k => p x k m) ∧ IsPOVM Px ∧
        cloningProb A = ∫ k, (N : ℝ)⁻¹ * ∑ m ∈ A.M0, ∑ x, p x k m * ((Px x * Q.σ k m).trace).re ∂Q.π := by
    intro N A hA
    obtain ⟨ι, hι, P, φ, hP, hPs, hφ, hΦ⟩ := eb_form A.Φ hA.2.2.2.1.2 hA.2.2.2.2
    exact formula Q N ebChannels A hA P (fun i => vecMulVec (φ i) (star (φ i))) hP hPs
      (fun i => Matrix.posSemidef_vecMulVec_self_star _) (fun i => trace_vecMulVec_unit _ (hφ i)) hΦ
  have part2 : ∀ (N ℓ : ℕ) (M0 : Finset Q.M) (p : Fin ℓ → Q.K → Q.M → ℝ)
      (Px : Fin ℓ → Matrix Q.ι Q.ι ℂ),
      M0.card = N → (∀ x k, (∀ m ∈ M0, 0 ≤ p x k m) ∧ ∑ m ∈ M0, p x k m = 1) →
      (∀ x m, Measurable fun k => p x k m) → IsPOVM Px →
      ∃ A : AttackData Q 1 1, IsCloningAttack N measChannels A ∧ A.M0 = M0 ∧
        cloningProb A = ∫ k, (N : ℝ)⁻¹ * ∑ m ∈ M0, ∑ x, p x k m * ((Px x * Q.σ k m).trace).re ∂Q.π := by
    intro N ℓ M0 p Px hcard hp hpm hPx
    obtain ⟨h1, _, h3, h4⟩ := mk_props Q N ℓ M0 p Px hcard hp hpm hPx
    exact ⟨mkAttack Q ℓ M0 p Px, h1, h3, h4⟩
  refine ⟨part1, part2, fun N => ?_⟩
  unfold cloningValue
  show sSup (Set.range fun A : {A : AttackData Q 1 1 // IsCloningAttack N ebChannels A} => cloningProb A.1) =
    sSup (Set.range fun A : {A : AttackData Q 1 1 // IsCloningAttack N measChannels A} => cloningProb A.1)
  congr 1
  ext v
  simp only [Set.mem_range, Subtype.exists]
  constructor
  · rintro ⟨A, hA, rfl⟩
    obtain ⟨ℓ, p, Px, hp, hpm, hPx, hval⟩ := part1 N A hA
    obtain ⟨h1, _, _, h4⟩ := mk_props Q N ℓ A.M0 p Px hA.1 hp hpm hPx
    exact ⟨mkAttack Q ℓ A.M0 p Px, h1, by rw [h4, hval]⟩
  · rintro ⟨A, hA, rfl⟩
    obtain ⟨P, W, hPOVM, hΦ⟩ := hA.2.2.2.2
    obtain ⟨ℓ, p, Px, hp, hpm, hPx, hval⟩ := formula Q N measChannels A hA P
      (fun x => piKron (fun i => (W i : Matrix (Fin (A.b i)) (Fin (A.b i)) ℂ) *
        Matrix.single (x i) (x i) 1 * star (W i : Matrix (Fin (A.b i)) (Fin (A.b i)) ℂ)))
      hPOVM.1 hPOVM.2 (fun x => (meas_omega rfl A.b W x).1) (fun x => (meas_omega rfl A.b W x).2)
      (fun τ => hΦ τ)
    obtain ⟨_, h2, _, h4⟩ := mk_props Q N ℓ A.M0 p Px hA.1 hp hpm hPx
    exact ⟨mkAttack Q ℓ A.M0 p Px, h2, by rw [h4, hval]⟩
