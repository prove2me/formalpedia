-- Prove2me | solution 1 for ShendeQSD.Synthesis.csd
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-17T17:49:48.119705+00:00
-- url     : https://prove2.me/submissions/2c29b78a-70ea-4a74-be08-21114d270816

import Definitions.hex_50.hex_86.Def_ShendeQSD_Synthesis_mux2
import Definitions.hex_ea.hex_39.Def_ShendeQSD_Synthesis_csMat
import Definitions.hex_a0.hex_3a.Def_ShendeQSD_Synthesis_muxRot
import Definitions.hex_cc.hex_c4.Def_ShendeQSD_Synthesis_ry

open scoped Matrix
open ShendeQSD.Synthesis

namespace SolCSD

private lemma mux2_mul {ι : Type*} [Fintype ι] (A₀ A₁ B₀ B₁ : Matrix ι ι ℂ) :
    mux2 A₀ A₁ * mux2 B₀ B₁ = mux2 (A₀ * B₀) (A₁ * B₁) := by
  ext ⟨a, i⟩ ⟨b, j⟩
  cases a <;> cases b <;>
    simp [mux2, Matrix.mul_apply, Fintype.sum_prod_type]

private lemma mux2_one {ι : Type*} [DecidableEq ι] :
    mux2 (1 : Matrix ι ι ℂ) (1 : Matrix ι ι ℂ) = 1 := by
  ext ⟨a, i⟩ ⟨b, j⟩
  cases a <;> cases b <;> simp [mux2, Matrix.one_apply]

private lemma mux2_mem_unitaryGroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ} (hA : A ∈ Matrix.unitaryGroup ι ℂ) (hB : B ∈ Matrix.unitaryGroup ι ℂ) :
    mux2 A B ∈ Matrix.unitaryGroup (Bool × ι) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  have hA' : Aᴴ * A = 1 := Matrix.mem_unitaryGroup_iff'.mp hA
  have hB' : Bᴴ * B = 1 := Matrix.mem_unitaryGroup_iff'.mp hB
  ext ⟨a, i⟩ ⟨b, j⟩
  cases a <;> cases b
  · have := congrFun (congrFun hA' i) j
    simpa [mux2, Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type,
      Matrix.one_apply] using this
  · simp [mux2, Matrix.mul_apply, Fintype.sum_prod_type]
  · simp [mux2, Matrix.mul_apply, Fintype.sum_prod_type]
  · have := congrFun (congrFun hB' i) j
    simpa [mux2, Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type,
      Matrix.one_apply] using this

private lemma csMat_mem_unitaryGroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C S : ι → ℝ) (hCS : ∀ i, C i ^ 2 + S i ^ 2 = 1) :
    csMat C S ∈ Matrix.unitaryGroup (Bool × ι) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  ext ⟨a, i⟩ ⟨b, j⟩
  by_cases hij : i = j
  · subst hij
    have hsq : ((C i : ℝ) : ℂ) * ((C i : ℝ) : ℂ) + ((S i : ℝ) : ℂ) * ((S i : ℝ) : ℂ) = 1 := by
      exact_mod_cast (by linarith [hCS i] : C i * C i + S i * S i = 1)
    cases a <;> cases b <;>
      simp [csMat, Matrix.mul_apply, Fintype.sum_prod_type]
    · rw [add_comm]; exact hsq
    · ring
    · ring
    · exact hsq
  · cases a <;> cases b <;>
      simp [csMat, Matrix.mul_apply, Fintype.sum_prod_type, hij, Ne.symm hij]

/-- If `Mᴴ * M = diag(r^2)` for real `r : ι → ℝ`, then `M = Q * diag(r)` for some unitary `Q`. -/
private lemma exists_unitary_mul_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) (r : ι → ℝ)
    (hM : Mᴴ * M = Matrix.diagonal fun i => ((r i : ℝ) : ℂ) ^ 2) :
    ∃ Q ∈ Matrix.unitaryGroup ι ℂ, M = Q * Matrix.diagonal fun i => (r i : ℂ) := by
  rcases isEmpty_or_nonempty ι with hE | hNE
  · exact ⟨1, one_mem _, Subsingleton.elim _ _⟩
  let col : ι → EuclideanSpace ℂ ι := fun j => WithLp.toLp 2 (fun k => M k j)
  have hinner : ∀ a b : ι,
      inner ℂ (col a) (col b) = if a = b then ((r a : ℝ) : ℂ) ^ 2 else 0 := by
    intro a b
    have hab := congrFun (congrFun hM a) b
    rw [Matrix.mul_apply] at hab
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    have hEq : dotProduct (col b).ofLp (star (col a).ofLp) = ∑ k, Mᴴ a k * M k b := by
      simp only [dotProduct, col, Pi.star_apply, Matrix.conjTranspose_apply, mul_comm]
    rw [hEq, hab]
    by_cases h : a = b
    · subst h; simp
    · simp [h]
  have hcol_zero : ∀ j, r j = 0 → ∀ k, M k j = 0 := by
    intro j hj k
    have h0 : inner ℂ (col j) (col j) = 0 := by rw [hinner j j]; simp [hj]
    have hcz : col j = 0 := inner_self_eq_zero.mp h0
    exact congrFun (congrArg WithLp.ofLp hcz) k
  let v : {i : ι // r i ≠ 0} → EuclideanSpace ℂ ι :=
    fun j => (((r j.1 : ℝ)⁻¹ : ℝ) : ℂ) • col j.1
  have hv_orth : Orthonormal ℂ v := by
    rw [orthonormal_iff_ite]
    intro a b
    simp only [v, inner_smul_left, inner_smul_right, hinner a.1 b.1, Complex.conj_ofReal]
    by_cases h : a = b
    · subst h
      simp only [↓reduceIte]
      have hne : (r a.1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr a.2
      push_cast
      field_simp [hne]
    · have hne : a.1 ≠ b.1 := fun h1 => h (Subtype.ext h1)
      simp [h, hne]
  let K : Submodule ℂ (EuclideanSpace ℂ ι) := Submodule.span ℂ (Set.range v)
  have hdimK : Module.finrank ℂ K = Fintype.card {i : ι // r i ≠ 0} := by
    let bv : Module.Basis {i : ι // r i ≠ 0} ℂ K :=
      Module.Basis.span hv_orth.linearIndependent
    rw [Module.finrank_eq_card_basis bv]
  have hcard_split :
      Fintype.card {i : ι // r i ≠ 0} + Fintype.card {i : ι // r i = 0} = Fintype.card ι := by
    have hc := Fintype.card_subtype_compl (p := fun i : ι => r i ≠ 0)
    simp only [not_ne_iff] at hc
    have hle := Fintype.card_subtype_le (p := fun i : ι => r i ≠ 0)
    omega
  have hdim_tot : Module.finrank ℂ (EuclideanSpace ℂ ι) = Fintype.card ι := by
    simp [finrank_euclideanSpace]
  have hdim_perp : Module.finrank ℂ (Kᗮ) = Fintype.card {i : ι // r i = 0} := by
    have hadd := Submodule.finrank_add_finrank_orthogonal K
    omega
  let e_perp : Fin (Module.finrank ℂ Kᗮ) ≃ {i : ι // r i = 0} :=
    (finCongr hdim_perp).trans (Fintype.equivFin {i : ι // r i = 0}).symm
  let b_perp : OrthonormalBasis {i : ι // r i = 0} ℂ Kᗮ :=
    (stdOrthonormalBasis ℂ Kᗮ).reindex e_perp
  let vec : ι → EuclideanSpace ℂ ι := fun i =>
    if h : r i ≠ 0 then v ⟨i, h⟩ else (b_perp ⟨i, not_ne_iff.mp h⟩ : EuclideanSpace ℂ ι)
  have hvec_orth : Orthonormal ℂ vec := by
    rw [orthonormal_iff_ite]
    intro i j
    by_cases hi : r i ≠ 0 <;> by_cases hj : r j ≠ 0
    · dsimp only [vec]; rw [dif_pos hi, dif_pos hj]
      have := orthonormal_iff_ite.mp hv_orth ⟨i, hi⟩ ⟨j, hj⟩
      simpa [Subtype.mk.injEq] using this
    · have hij : i ≠ j := fun h => hj (h ▸ hi)
      dsimp only [vec]; rw [dif_pos hi, dif_neg hj, if_neg hij]
      have hvK : v ⟨i, hi⟩ ∈ K := Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩
      have hbK : (b_perp ⟨j, not_ne_iff.mp hj⟩ : EuclideanSpace ℂ ι) ∈ Kᗮ :=
        (b_perp ⟨j, not_ne_iff.mp hj⟩).2
      exact (Submodule.mem_orthogonal K _).mp hbK _ hvK
    · have hij : i ≠ j := fun h => hi (h ▸ hj)
      dsimp only [vec]; rw [dif_neg hi, dif_pos hj, if_neg hij]
      have hvK : v ⟨j, hj⟩ ∈ K := Submodule.subset_span ⟨⟨j, hj⟩, rfl⟩
      have hbK : (b_perp ⟨i, not_ne_iff.mp hi⟩ : EuclideanSpace ℂ ι) ∈ Kᗮ :=
        (b_perp ⟨i, not_ne_iff.mp hi⟩).2
      rw [inner_eq_zero_symm]
      exact (Submodule.mem_orthogonal K _).mp hbK _ hvK
    · dsimp only [vec]; rw [dif_neg hi, dif_neg hj]
      change inner ℂ (b_perp ⟨i, not_ne_iff.mp hi⟩) (b_perp ⟨j, not_ne_iff.mp hj⟩) = _
      have := orthonormal_iff_ite.mp b_perp.orthonormal ⟨i, not_ne_iff.mp hi⟩ ⟨j, not_ne_iff.mp hj⟩
      simpa [Subtype.mk.injEq] using this
  have hcard : Fintype.card ι = Module.finrank ℂ (EuclideanSpace ℂ ι) := hdim_tot.symm
  let b0 := basisOfOrthonormalOfCardEqFinrank hvec_orth hcard
  have hb0_coe : (b0 : ι → EuclideanSpace ℂ ι) = vec := by
    ext i; simp [b0, basisOfOrthonormalOfCardEqFinrank]
  let b : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι) :=
    b0.toOrthonormalBasis (by rw [hb0_coe]; exact hvec_orth)
  let Q : Matrix ι ι ℂ := (EuclideanSpace.basisFun ι ℂ).toBasis.toMatrix b.toBasis
  have hQ : Q ∈ Matrix.unitaryGroup ι ℂ :=
    (EuclideanSpace.basisFun ι ℂ).toMatrix_orthonormalBasis_mem_unitary b
  refine ⟨Q, hQ, ?_⟩
  ext k j
  have hQkj : Q k j = (vec j).ofLp k := by
    have h1 : Q k j = (b j).ofLp k := rfl
    have hbj : b j = vec j := by rw [← hb0_coe]; simp [b]
    rw [h1, hbj]
  rw [Matrix.mul_diagonal, hQkj]
  by_cases hj : r j ≠ 0
  · dsimp only [vec]; rw [dif_pos hj]
    simp only [v, col, PiLp.smul_apply, smul_eq_mul]
    have hne : (r j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hj
    push_cast
    field_simp [hne]
  · have hr0 : r j = 0 := not_ne_iff.mp hj
    rw [hr0, Complex.ofReal_zero, mul_zero, hcol_zero j hr0 k]

end SolCSD

theorem solution {ι : Type*} [Fintype ι] [DecidableEq ι] :
    (∀ U ∈ Matrix.unitaryGroup (Bool × ι) ℂ,
      ∃ A₁ ∈ Matrix.unitaryGroup ι ℂ, ∃ B₁ ∈ Matrix.unitaryGroup ι ℂ,
      ∃ A₂ ∈ Matrix.unitaryGroup ι ℂ, ∃ B₂ ∈ Matrix.unitaryGroup ι ℂ,
      ∃ C S : ι → ℝ, (∀ i, C i ^ 2 + S i ^ 2 = 1) ∧
        U = mux2 A₁ B₁ * csMat C S * mux2 A₂ B₂) ∧
    (∀ A₁ ∈ Matrix.unitaryGroup ι ℂ, ∀ B₁ ∈ Matrix.unitaryGroup ι ℂ,
      ∀ A₂ ∈ Matrix.unitaryGroup ι ℂ, ∀ B₂ ∈ Matrix.unitaryGroup ι ℂ,
      ∀ C S : ι → ℝ, (∀ i, C i ^ 2 + S i ^ 2 = 1) →
        mux2 A₁ B₁ * csMat C S * mux2 A₂ B₂ ∈ Matrix.unitaryGroup (Bool × ι) ℂ) ∧
    (∀ C S : ι → ℝ, (∀ i, C i ^ 2 + S i ^ 2 = 1) → ∃ θ : ι → ℝ, csMat C S = muxRot ry θ) := by
  refine ⟨?_, ?_, ?_⟩
  · intro U hU
    let U00 : Matrix ι ι ℂ := Matrix.of fun i j => U (false, i) (false, j)
    let U01 : Matrix ι ι ℂ := Matrix.of fun i j => U (false, i) (true, j)
    let U10 : Matrix ι ι ℂ := Matrix.of fun i j => U (true, i) (false, j)
    let U11 : Matrix ι ι ℂ := Matrix.of fun i j => U (true, i) (true, j)
    have hU' : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
    have hblock00 : U00ᴴ * U00 + U10ᴴ * U10 = 1 := by
      ext i j
      have hij := congrFun (congrFun hU' (false, i)) (false, j)
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type,
        Fintype.sum_bool, Matrix.one_apply, Prod.mk.injEq, true_and] at hij
      rw [add_comm] at hij
      simpa [U00, U10, Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.one_apply] using hij
    let H : Matrix ι ι ℂ := U00ᴴ * U00
    have hH : H.IsHermitian := Matrix.isHermitian_conjTranspose_mul_self U00
    let W : Matrix ι ι ℂ := (hH.eigenvectorUnitary : Matrix ι ι ℂ)
    have hW : W ∈ Matrix.unitaryGroup ι ℂ := hH.eigenvectorUnitary.2
    have hW' : Wᴴ * W = 1 := Matrix.mem_unitaryGroup_iff'.mp hW
    let lam : ι → ℝ := hH.eigenvalues
    have hdiag0 : (U00 * W)ᴴ * (U00 * W) = Matrix.diagonal fun i => (lam i : ℂ) := by
      have hspec := hH.conjStarAlgAut_star_eigenvectorUnitary
      rw [Unitary.conjStarAlgAut_star_apply] at hspec
      have hspec' : Wᴴ * (U00ᴴ * U00) * W = Matrix.diagonal fun i => (lam i : ℂ) := by
        simpa [H, W, lam, Matrix.star_eq_conjTranspose, Matrix.mul_assoc, Function.comp_def]
          using hspec
      simpa [Matrix.conjTranspose_mul, Matrix.mul_assoc] using hspec'
    have hdiag1 : (U10 * W)ᴴ * (U10 * W) = Matrix.diagonal fun i => ((1 - lam i : ℝ) : ℂ) := by
      have hU10 : U10ᴴ * U10 = 1 - U00ᴴ * U00 := eq_sub_of_add_eq' hblock00
      calc
        (U10 * W)ᴴ * (U10 * W) = Wᴴ * (U10ᴴ * U10) * W := by
          simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = Wᴴ * (1 - U00ᴴ * U00) * W := by rw [hU10]
        _ = Wᴴ * W - Wᴴ * (U00ᴴ * U00) * W := by
          simp [Matrix.mul_sub, Matrix.sub_mul]
        _ = 1 - Matrix.diagonal fun i => (lam i : ℂ) := by
          rw [hW', ← hdiag0]; simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = Matrix.diagonal fun i => ((1 - lam i : ℝ) : ℂ) := by
          ext i j
          by_cases h : i = j
          · subst h; simp
          · simp [h]
    have hstar_re_nonneg : ∀ z : ℂ, 0 ≤ (star z * z).re := fun z => by
      rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
      exact Complex.normSq_nonneg z
    have hlam_nonneg : ∀ i, 0 ≤ lam i := by
      intro i
      have hi := congrFun (congrFun hdiag0 i) i
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply_eq] at hi
      have hre := congrArg Complex.re hi
      simp only [Complex.ofReal_re, Complex.re_sum] at hre
      rw [← hre]
      exact Finset.sum_nonneg fun k _ => hstar_re_nonneg _
    have hlam_le_one : ∀ i, lam i ≤ 1 := by
      intro i
      have hi := congrFun (congrFun hdiag1 i) i
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply_eq] at hi
      have hre := congrArg Complex.re hi
      simp only [Complex.ofReal_re, Complex.re_sum] at hre
      have hnonneg : 0 ≤ 1 - lam i := by
        rw [← hre]
        exact Finset.sum_nonneg fun k _ => hstar_re_nonneg _
      linarith
    let C : ι → ℝ := fun i => Real.sqrt (lam i)
    let S : ι → ℝ := fun i => Real.sqrt (1 - lam i)
    have hCsq : ∀ i, C i ^ 2 = lam i := fun i => Real.sq_sqrt (hlam_nonneg i)
    have hSsq : ∀ i, S i ^ 2 = 1 - lam i := fun i => Real.sq_sqrt (by linarith [hlam_le_one i])
    have hCS : ∀ i, C i ^ 2 + S i ^ 2 = 1 := fun i => by linarith [hCsq i, hSsq i]
    have hdiag0' : (U00 * W)ᴴ * (U00 * W) = Matrix.diagonal fun i => ((C i : ℝ) : ℂ) ^ 2 := by
      rw [hdiag0]; congr 1; ext i; exact_mod_cast (hCsq i).symm
    have hdiag1' : (U10 * W)ᴴ * (U10 * W) = Matrix.diagonal fun i => ((S i : ℝ) : ℂ) ^ 2 := by
      rw [hdiag1]; congr 1; ext i; exact_mod_cast (hSsq i).symm
    obtain ⟨A₁, hA₁, hU00W⟩ := SolCSD.exists_unitary_mul_diagonal (U00 * W) C hdiag0'
    obtain ⟨B₁, hB₁, hU10W⟩ := SolCSD.exists_unitary_mul_diagonal (U10 * W) S hdiag1'
    let dC : Matrix ι ι ℂ := Matrix.diagonal fun i => (C i : ℂ)
    let dS : Matrix ι ι ℂ := Matrix.diagonal fun i => (S i : ℂ)
    let N₀ : Matrix ι ι ℂ := A₁ᴴ * U01
    let N₁ : Matrix ι ι ℂ := B₁ᴴ * U11
    let X : Matrix (Bool × ι) (Bool × ι) ℂ :=
      mux2 A₁ᴴ B₁ᴴ * U * mux2 W (1 : Matrix ι ι ℂ)
    have hA₁H : A₁ᴴ ∈ Matrix.unitaryGroup ι ℂ := by
      rw [← Matrix.star_eq_conjTranspose]; exact Unitary.star_mem hA₁
    have hB₁H : B₁ᴴ ∈ Matrix.unitaryGroup ι ℂ := by
      rw [← Matrix.star_eq_conjTranspose]; exact Unitary.star_mem hB₁
    have hX_unit : X ∈ Matrix.unitaryGroup (Bool × ι) ℂ :=
      mul_mem
        (mul_mem (SolCSD.mux2_mem_unitaryGroup hA₁H hB₁H) hU)
        (SolCSD.mux2_mem_unitaryGroup hW (one_mem _))
    have hA₁_mul : A₁ᴴ * A₁ = 1 := Matrix.mem_unitaryGroup_iff'.mp hA₁
    have hB₁_mul : B₁ᴴ * B₁ = 1 := Matrix.mem_unitaryGroup_iff'.mp hB₁
    have hX00 : ∀ i j, X (false, i) (false, j) = dC i j := by
      intro i j
      have h1 : A₁ᴴ * (U00 * W) = dC := by
        rw [hU00W, ← Matrix.mul_assoc, hA₁_mul, one_mul]
      have hij := congrFun (congrFun h1 i) j
      rw [← hij]
      simp [X, U00, mux2, Matrix.mul_apply, Fintype.sum_prod_type, Finset.mul_sum, mul_assoc]
    have hX10 : ∀ i j, X (true, i) (false, j) = dS i j := by
      intro i j
      have h1 : B₁ᴴ * (U10 * W) = dS := by
        rw [hU10W, ← Matrix.mul_assoc, hB₁_mul, one_mul]
      have hij := congrFun (congrFun h1 i) j
      rw [← hij]
      simp [X, U10, mux2, Matrix.mul_apply, Fintype.sum_prod_type, Finset.mul_sum, mul_assoc]
    have hX01 : ∀ i j, X (false, i) (true, j) = N₀ i j := by
      intro i j
      simp [X, N₀, U01, mux2, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply]
    have hX11 : ∀ i j, X (true, i) (true, j) = N₁ i j := by
      intro i j
      simp [X, N₁, U11, mux2, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply]
    have hX' : Xᴴ * X = 1 := Matrix.mem_unitaryGroup_iff'.mp hX_unit
    have hdC_H : dCᴴ = dC := by
      ext i j
      by_cases h : i = j
      · subst h; simp [dC]
      · simp [dC, Matrix.conjTranspose_apply, h, Ne.symm h]
    have hdS_H : dSᴴ = dS := by
      ext i j
      by_cases h : i = j
      · subst h; simp [dS]
      · simp [dS, Matrix.conjTranspose_apply, h, Ne.symm h]
    have h_orth : dC * N₀ + dS * N₁ = 0 := by
      ext i j
      have hij := congrFun (congrFun hX' (false, i)) (true, j)
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type,
        Fintype.sum_bool, Matrix.one_apply, Prod.mk.injEq, Bool.false_eq_true, false_and,
        ↓reduceIte] at hij
      simp only [hX00, hX10, hX01, hX11] at hij
      have h1 : (dCᴴ * N₀ + dSᴴ * N₁) i j = 0 := by
        rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply]
        simp only [Matrix.conjTranspose_apply]
        rw [add_comm]
        exact hij
      rw [hdC_H, hdS_H] at h1
      simpa using h1
    have h_norm : N₀ᴴ * N₀ + N₁ᴴ * N₁ = 1 := by
      ext i j
      have hij := congrFun (congrFun hX' (true, i)) (true, j)
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type,
        Fintype.sum_bool, Matrix.one_apply, Prod.mk.injEq, true_and] at hij
      simp only [hX01, hX11] at hij
      rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, Matrix.one_apply]
      simp only [Matrix.conjTranspose_apply]
      rw [add_comm]
      exact hij
    have hdCS_comm : dC * dS = dS * dC := by
      rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
      congr 1; ext i; ring
    have hdCS_sum : dC * dC + dS * dS = 1 := by
      rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
      ext i j
      by_cases h : i = j
      · subst h
        simp only [Matrix.add_apply, Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
        exact_mod_cast (by linarith [hCS i] : C i * C i + S i * S i = 1)
      · simp [h]
    have hdSN₁ : dS * N₁ = -(dC * N₀) := eq_neg_of_add_eq_zero_right h_orth
    have hdCN₀ : dC * N₀ = -(dS * N₁) := eq_neg_of_add_eq_zero_left h_orth
    let B₂ : Matrix ι ι ℂ := -(dS * N₀) + dC * N₁
    have hB₂_unit : B₂ ∈ Matrix.unitaryGroup ι ℂ := by
      rw [Matrix.mem_unitaryGroup_iff']
      have hB₂H : B₂ᴴ = -(N₀ᴴ * dS) + N₁ᴴ * dC := by
        simp [B₂, Matrix.conjTranspose_add, Matrix.conjTranspose_neg, Matrix.conjTranspose_mul,
          hdC_H, hdS_H]
      rw [Matrix.star_eq_conjTranspose, hB₂H]
      have hterm1 : N₀ᴴ * dS * (dC * N₁) = -(N₀ᴴ * (dC * dC) * N₀) := by
        calc
          N₀ᴴ * dS * (dC * N₁) = N₀ᴴ * (dS * dC) * N₁ := by simp [Matrix.mul_assoc]
          _ = N₀ᴴ * (dC * dS) * N₁ := by rw [hdCS_comm]
          _ = N₀ᴴ * dC * (dS * N₁) := by simp [Matrix.mul_assoc]
          _ = N₀ᴴ * dC * (-(dC * N₀)) := by rw [hdSN₁]
          _ = -(N₀ᴴ * (dC * dC) * N₀) := by simp [Matrix.mul_assoc]
      have hterm2 : N₁ᴴ * dC * (dS * N₀) = -(N₁ᴴ * (dS * dS) * N₁) := by
        calc
          N₁ᴴ * dC * (dS * N₀) = N₁ᴴ * (dC * dS) * N₀ := by simp [Matrix.mul_assoc]
          _ = N₁ᴴ * (dS * dC) * N₀ := by rw [hdCS_comm]
          _ = N₁ᴴ * dS * (dC * N₀) := by simp [Matrix.mul_assoc]
          _ = N₁ᴴ * dS * (-(dS * N₁)) := by rw [hdCN₀]
          _ = -(N₁ᴴ * (dS * dS) * N₁) := by simp [Matrix.mul_assoc]
      calc
        (-(N₀ᴴ * dS) + N₁ᴴ * dC) * (-(dS * N₀) + dC * N₁)
            = N₀ᴴ * (dS * dS) * N₀ - N₀ᴴ * dS * (dC * N₁) - N₁ᴴ * dC * (dS * N₀) +
              N₁ᴴ * (dC * dC) * N₁ := by
              rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
              simp only [neg_mul, mul_neg, neg_neg, Matrix.mul_assoc]
              abel
        _ = N₀ᴴ * (dS * dS) * N₀ + N₀ᴴ * (dC * dC) * N₀ +
            N₁ᴴ * (dS * dS) * N₁ + N₁ᴴ * (dC * dC) * N₁ := by
              rw [hterm1, hterm2]; abel
        _ = N₀ᴴ * (dC * dC + dS * dS) * N₀ + N₁ᴴ * (dC * dC + dS * dS) * N₁ := by
              rw [Matrix.mul_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul]
              abel
        _ = N₀ᴴ * N₀ + N₁ᴴ * N₁ := by rw [hdCS_sum, mul_one, mul_one]
        _ = 1 := h_norm
    have hN₀_eq : -(dS * B₂) = N₀ := by
      calc
        -(dS * (-(dS * N₀) + dC * N₁))
            = (dS * dS) * N₀ - (dS * dC) * N₁ := by
              rw [Matrix.mul_add, neg_add, Matrix.mul_neg, neg_neg, sub_eq_add_neg]
              simp only [Matrix.mul_assoc]
        _ = (dS * dS) * N₀ - dC * (dS * N₁) := by rw [← hdCS_comm]; simp only [Matrix.mul_assoc]
        _ = (dS * dS) * N₀ - dC * (-(dC * N₀)) := by rw [hdSN₁]
        _ = (dC * dC + dS * dS) * N₀ := by
              rw [Matrix.mul_neg, sub_neg_eq_add, add_comm, Matrix.add_mul]
              simp only [Matrix.mul_assoc]
        _ = N₀ := by rw [hdCS_sum, one_mul]
    have hN₁_eq : dC * B₂ = N₁ := by
      calc
        dC * (-(dS * N₀) + dC * N₁)
            = -((dC * dS) * N₀) + (dC * dC) * N₁ := by
              rw [Matrix.mul_add, Matrix.mul_neg]
              simp only [Matrix.mul_assoc]
        _ = -(dS * (dC * N₀)) + (dC * dC) * N₁ := by rw [hdCS_comm, Matrix.mul_assoc]
        _ = -(dS * (-(dS * N₁))) + (dC * dC) * N₁ := by rw [hdCN₀]
        _ = (dC * dC + dS * dS) * N₁ := by
              rw [Matrix.mul_neg, neg_neg, add_comm, Matrix.add_mul]
              simp only [Matrix.mul_assoc]
        _ = N₁ := by rw [hdCS_sum, one_mul]
    have hX_eq : X = csMat C S * mux2 (1 : Matrix ι ι ℂ) B₂ := by
      ext ⟨a, i⟩ ⟨b, j⟩
      cases a <;> cases b
      · rw [hX00]
        simp [csMat, mux2, dC, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply,
          Matrix.diagonal_apply]
      · rw [hX01, ← hN₀_eq]
        simp [csMat, mux2, dS, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.diagonal_apply]
      · rw [hX10]
        simp [csMat, mux2, dS, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply,
          Matrix.diagonal_apply]
      · rw [hX11, ← hN₁_eq]
        simp [csMat, mux2, dC, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.diagonal_apply]
    let A₂ : Matrix ι ι ℂ := Wᴴ
    have hA₂ : A₂ ∈ Matrix.unitaryGroup ι ℂ := by
      dsimp only [A₂]; rw [← Matrix.star_eq_conjTranspose]; exact Unitary.star_mem hW
    refine ⟨A₁, hA₁, B₁, hB₁, A₂, hA₂, B₂, hB₂_unit, C, S, hCS, ?_⟩
    have hA₁_mul' : A₁ * A₁ᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hA₁
    have hB₁_mul' : B₁ * B₁ᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hB₁
    have hW_mul' : W * Wᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hW
    calc
      U = 1 * U * 1 := by simp
      _ = (mux2 A₁ B₁ * mux2 A₁ᴴ B₁ᴴ) * U * (mux2 W 1 * mux2 Wᴴ 1) := by
            simp only [SolCSD.mux2_mul, hA₁_mul', hB₁_mul', hW_mul', mul_one, SolCSD.mux2_one,
              one_mul]
      _ = mux2 A₁ B₁ * X * mux2 Wᴴ 1 := by simp [X, Matrix.mul_assoc]
      _ = mux2 A₁ B₁ * (csMat C S * mux2 1 B₂) * mux2 Wᴴ 1 := by rw [hX_eq]
      _ = mux2 A₁ B₁ * csMat C S * (mux2 1 B₂ * mux2 Wᴴ 1) := by simp [Matrix.mul_assoc]
      _ = mux2 A₁ B₁ * csMat C S * mux2 A₂ B₂ := by
            rw [SolCSD.mux2_mul, one_mul, mul_one]
  · intro A₁ hA₁ B₁ hB₁ A₂ hA₂ B₂ hB₂ C S hCS
    exact mul_mem
      (mul_mem (SolCSD.mux2_mem_unitaryGroup hA₁ hB₁)
        (SolCSD.csMat_mem_unitaryGroup C S hCS))
      (SolCSD.mux2_mem_unitaryGroup hA₂ hB₂)
  · intro C S hCS
    let z : ι → ℂ := fun i => ⟨C i, -S i⟩
    let θ : ι → ℝ := fun i => 2 * Complex.arg (z i)
    refine ⟨θ, ?_⟩
    have hz_norm : ∀ i, ‖z i‖ = 1 := by
      intro i
      rw [Complex.norm_eq_sqrt_sq_add_sq]
      simp only [z]
      have h : C i ^ 2 + (-S i) ^ 2 = 1 := by linarith [hCS i]
      rw [h, Real.sqrt_one]
    have hcos : ∀ i, Real.cos (θ i / 2) = C i := by
      intro i
      have harg : θ i / 2 = Complex.arg (z i) := by simp [θ]
      rw [harg]
      have hpolar := Complex.norm_mul_exp_arg_mul_I (z i)
      rw [hz_norm i, Complex.ofReal_one, one_mul] at hpolar
      have hre := congrArg Complex.re hpolar
      simpa [Complex.exp_ofReal_mul_I_re, z] using hre
    have hsin : ∀ i, Real.sin (θ i / 2) = -S i := by
      intro i
      have harg : θ i / 2 = Complex.arg (z i) := by simp [θ]
      rw [harg]
      have hpolar := Complex.norm_mul_exp_arg_mul_I (z i)
      rw [hz_norm i, Complex.ofReal_one, one_mul] at hpolar
      have him := congrArg Complex.im hpolar
      simpa [Complex.exp_ofReal_mul_I_im, z] using him
    ext ⟨a, i⟩ ⟨b, j⟩
    by_cases hij : i = j
    · subst hij
      cases a <;> cases b <;>
        simp only [csMat, muxRot, ry, Matrix.of_apply, ↓reduceIte, hcos i, hsin i, neg_neg]
    · simp [csMat, muxRot, hij]
