-- Prove2me | solution 1 for FowlerLSQC.Canonical.exists_real_orthogonal_diagonalization
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-07T16:36:29.263791+00:00
-- url     : https://prove2.me/submissions/76e5bbde-8ccc-4f53-b636-b95ef2fb3925

import Mathlib
import Definitions.hex_3a.hex_9f.Def_FowlerLSQC_Canonical_magicQ

open scoped Matrix RealInnerProductSpace
open FowlerLSQC.Canonical

private lemma sq_sqrt_two_complex : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num

private lemma sqrt_two_ne_zero_complex : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
  exact_mod_cast (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)).ne'

private lemma magicQ_mul_conjTranspose : magicQ * magicQᴴ = 1 := by
  have h2 := sq_sqrt_two_complex
  have hne := sqrt_two_ne_zero_complex
  ext ⟨a, b⟩ ⟨c, d⟩
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp [magicQ, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_four] <;>
    field_simp [hne] <;>
    ring_nf <;>
    simp [h2, Complex.I_sq] <;>
    ring

private lemma magicQ_conjTranspose_mul : magicQᴴ * magicQ = 1 := by
  have h2 := sq_sqrt_two_complex
  have hne := sqrt_two_ne_zero_complex
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [magicQ, Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type] <;>
    field_simp [hne] <;>
    ring_nf <;>
    simp [h2, Complex.I_sq]

private def boolProdEquivFin4 : Bool × Bool ≃ Fin 4 where
  toFun
    | (false, false) => 0
    | (false, true) => 1
    | (true, false) => 2
    | (true, true) => 3
  invFun
    | ⟨0, _⟩ => (false, false)
    | ⟨1, _⟩ => (false, true)
    | ⟨2, _⟩ => (true, false)
    | ⟨3, _⟩ => (true, true)
  left_inv := by rintro ⟨a, b⟩; cases a <;> cases b <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private lemma det_magicQ_conj (A : Matrix (Bool × Bool) (Bool × Bool) ℂ) :
    (magicQᴴ * A * magicQ).det = A.det := by
  let Q' : Matrix (Fin 4) (Fin 4) ℂ := magicQ.submatrix boolProdEquivFin4.symm id
  let A' : Matrix (Fin 4) (Fin 4) ℂ := A.reindex boolProdEquivFin4 boolProdEquivFin4
  have hmul : magicQᴴ * A * magicQ = Q'ᴴ * A' * Q' := by
    ext i j
    simp only [Q', A', Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply,
      Matrix.reindex_apply, id_eq]
    rw [← Equiv.sum_comp boolProdEquivFin4.symm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Equiv.sum_comp boolProdEquivFin4.symm]
  have hQ' : Q'ᴴ * Q' = 1 := by
    ext i j
    have h := congrFun (congrFun magicQ_conjTranspose_mul i) j
    simp only [Q', Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply, id_eq] at h ⊢
    rw [← Equiv.sum_comp boolProdEquivFin4.symm] at h
    exact h
  rw [hmul, Matrix.det_mul, Matrix.det_mul, mul_comm (Q'ᴴ.det * A'.det), ← mul_assoc,
    mul_comm Q'.det, ← Matrix.det_mul, hQ', Matrix.det_one, one_mul]
  exact Matrix.det_reindex_self boolProdEquivFin4 A

private lemma exists_common_orthonormalBasis :
    ∀ (n : ℕ) {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      (hn : Module.finrank ℝ E = n)
      (f g : E →ₗ[ℝ] E) (hf : f.IsSymmetric) (hg : g.IsSymmetric) (hcomm : f ∘ₗ g = g ∘ₗ f),
      ∃ (b : OrthonormalBasis (Fin n) ℝ E) (α β : Fin n → ℝ),
        ∀ i, f (b i) = α i • b i ∧ g (b i) = β i • b i := by
  intro n
  induction n with
  | zero =>
    intro E _ _ _ hn f g hf _ _
    refine ⟨hf.eigenvectorBasis hn, fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ n ih =>
    intro E _ _ _ hn f g hf hg hcomm
    have hpos : 0 < Module.finrank ℝ E := by omega
    let bf := hf.eigenvectorBasis hn
    let μ : ℝ := hf.eigenvalues hn ⟨0, Nat.succ_pos n⟩
    let v₀ : E := bf ⟨0, Nat.succ_pos n⟩
    have hv₀_eig : f v₀ = μ • v₀ := by
      simpa [v₀, μ, bf] using hf.apply_eigenvectorBasis hn ⟨0, Nat.succ_pos n⟩
    have hv₀_ne : v₀ ≠ 0 := by
      intro h0
      have hnorm : ‖v₀‖ = 1 := bf.orthonormal.1 _
      simp [h0] at hnorm
    let S : Submodule ℝ E := Module.End.eigenspace f μ
    have hv₀_mem : v₀ ∈ S := Module.End.mem_eigenspace_iff.mpr hv₀_eig
    have hS_nontriv : Nontrivial S := ⟨⟨⟨v₀, hv₀_mem⟩, 0, fun h => hv₀_ne (congrArg Subtype.val h)⟩⟩
    have hS_pos : 0 < Module.finrank ℝ S := Module.finrank_pos
    have hgS_maps : ∀ x ∈ S, g x ∈ S := by
      intro x hx
      rw [Module.End.mem_eigenspace_iff] at hx ⊢
      have hc : f (g x) = g (f x) := LinearMap.congr_fun hcomm x
      rw [hc, hx, map_smul]
    let gS : S →ₗ[ℝ] S := g.restrict hgS_maps
    have hgS_symm : gS.IsSymmetric := fun x y => hg x.1 y.1
    let bgS := hgS_symm.eigenvectorBasis rfl
    let ν : ℝ := hgS_symm.eigenvalues rfl ⟨0, hS_pos⟩
    let vS : S := bgS ⟨0, hS_pos⟩
    let v : E := vS.1
    have hv_norm : ‖v‖ = 1 := by
      have h1 : ‖vS‖ = 1 := bgS.orthonormal.1 ⟨0, hS_pos⟩
      simpa [v] using h1
    have hv_ne : v ≠ 0 := by
      intro h0; simp [h0] at hv_norm
    have hv_f : f v = μ • v := Module.End.mem_eigenspace_iff.mp vS.2
    have hv_g : g v = ν • v := by
      have h := hgS_symm.apply_eigenvectorBasis rfl ⟨0, hS_pos⟩
      exact congrArg Subtype.val h
    let K : Submodule ℝ E := Submodule.span ℝ {v}
    let W : Submodule ℝ E := Kᗮ
    have hK_dim : Module.finrank ℝ K = 1 := finrank_span_singleton hv_ne
    have hW_dim : Module.finrank ℝ W = n := by
      have hadd := Submodule.finrank_add_finrank_orthogonal K
      change Module.finrank ℝ Kᗮ = n
      omega
    have hfW_maps : ∀ x ∈ W, f x ∈ W := by
      intro x hx
      rw [Submodule.mem_orthogonal] at hx ⊢
      intro y hy
      rw [Submodule.mem_span_singleton] at hy
      rcases hy with ⟨c, rfl⟩
      rw [inner_smul_left, ← hf v x, hv_f, inner_smul_left, hx v (Submodule.subset_span (Set.mem_singleton v))]
      simp
    have hgW_maps : ∀ x ∈ W, g x ∈ W := by
      intro x hx
      rw [Submodule.mem_orthogonal] at hx ⊢
      intro y hy
      rw [Submodule.mem_span_singleton] at hy
      rcases hy with ⟨c, rfl⟩
      rw [inner_smul_left, ← hg v x, hv_g, inner_smul_left, hx v (Submodule.subset_span (Set.mem_singleton v))]
      simp
    let fW : W →ₗ[ℝ] W := f.restrict hfW_maps
    let gW : W →ₗ[ℝ] W := g.restrict hgW_maps
    have hfW_symm : fW.IsSymmetric := fun x y => hf x.1 y.1
    have hgW_symm : gW.IsSymmetric := fun x y => hg x.1 y.1
    have hcommW : fW ∘ₗ gW = gW ∘ₗ fW := by
      ext ⟨x, hx⟩
      exact LinearMap.congr_fun hcomm x
    obtain ⟨bW, αW, βW, hbW⟩ := ih hW_dim fW gW hfW_symm hgW_symm hcommW
    let vecs : Fin (n + 1) → E := Fin.cons v (fun i => (bW i : E))
    have hortho : Orthonormal ℝ vecs := by
      rw [orthonormal_iff_ite]
      intro i j
      refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
      · simp [vecs, hv_norm]
      · simp only [vecs, Fin.cons_zero, Fin.cons_succ, (Fin.succ_ne_zero j').symm, ite_false]
        have hmem : (bW j' : E) ∈ W := (bW j').2
        exact (Submodule.mem_orthogonal K _).mp hmem v (Submodule.subset_span (Set.mem_singleton v))
      · simp only [vecs, Fin.cons_zero, Fin.cons_succ, Fin.succ_ne_zero, ite_false]
        have hmem : (bW i' : E) ∈ W := (bW i').2
        rw [real_inner_comm]
        exact (Submodule.mem_orthogonal K _).mp hmem v (Submodule.subset_span (Set.mem_singleton v))
      · simp only [vecs, Fin.cons_succ, Fin.succ_inj]
        exact orthonormal_iff_ite.mp bW.orthonormal i' j'
    let b : OrthonormalBasis (Fin (n + 1)) ℝ E :=
      (basisOfLinearIndependentOfCardEqFinrank hortho.linearIndependent
        (by rw [Fintype.card_fin, hn])).toOrthonormalBasis (by
          simpa using hortho)
    refine ⟨b, Fin.cons μ αW, Fin.cons ν βW, ?_⟩
    intro i
    have hbi : b i = vecs i := by
      simp [b]
    rw [hbi]
    refine Fin.cases ?_ (fun i' => ?_) i
    · simp [vecs, hv_f, hv_g]
    · simp only [vecs, Fin.cons_succ]
      obtain ⟨hf', hg'⟩ := hbW i'
      exact ⟨congrArg Subtype.val hf', congrArg Subtype.val hg'⟩

private lemma map_ofReal_mul (A B : Matrix (Fin 4) (Fin 4) ℝ) :
    (A * B).map (fun x : ℝ => (x : ℂ)) =
      A.map (fun x : ℝ => (x : ℂ)) * B.map (fun x : ℝ => (x : ℂ)) := by
  ext i j
  simp [Matrix.mul_apply]

private lemma map_ofReal_one :
    ((1 : Matrix (Fin 4) (Fin 4) ℝ)).map (fun x : ℝ => (x : ℂ)) = 1 := by
  ext i j
  by_cases h : i = j <;> simp [Matrix.one_apply, h]

theorem solution
    (GS : Matrix (Bool × Bool) (Bool × Bool) ℂ) (hGS : GS ∈ Matrix.specialUnitaryGroup (Bool × Bool) ℂ) :
    ∃ O1t ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ, ∃ eps : Fin 4 → ℝ,
      ∑ k, eps k = 0 ∧
      (magicQᴴ * GS * magicQ)ᵀ * (magicQᴴ * GS * magicQ) =
        (O1t.map (fun x : ℝ => (x : ℂ)))ᵀ *
          Matrix.diagonal (fun k => Complex.exp (2 * (eps k : ℂ) * Complex.I)) *
          O1t.map (fun x : ℝ => (x : ℂ)) := by
  set U : Matrix (Fin 4) (Fin 4) ℂ := magicQᴴ * GS * magicQ
  set M : Matrix (Fin 4) (Fin 4) ℂ := Uᵀ * U
  have hGS_mul : GS * GSᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hGS.1
  have hGS_hmul : GSᴴ * GS = 1 := Matrix.mem_unitaryGroup_iff'.mp hGS.1
  have hU_mul : U * Uᴴ = 1 := by
    calc U * Uᴴ = magicQᴴ * GS * (magicQ * magicQᴴ) * GSᴴ * magicQ := by
          simp [U, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = magicQᴴ * (GS * GSᴴ) * magicQ := by
          simp [magicQ_mul_conjTranspose, Matrix.mul_assoc]
      _ = 1 := by simp [hGS_mul, magicQ_conjTranspose_mul]
  have hU_hmul : Uᴴ * U = 1 := by
    calc Uᴴ * U = magicQᴴ * GSᴴ * (magicQ * magicQᴴ) * GS * magicQ := by
          simp [U, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = magicQᴴ * (GSᴴ * GS) * magicQ := by
          simp [magicQ_mul_conjTranspose, Matrix.mul_assoc]
      _ = 1 := by simp [hGS_hmul, magicQ_conjTranspose_mul]
  have hU_det : U.det = 1 := by
    have hGS_det : GS.det = 1 := hGS.2
    rw [show U = magicQᴴ * GS * magicQ from rfl, det_magicQ_conj, hGS_det]
  have hUT_hmul : (Uᵀ)ᴴ * Uᵀ = 1 := by
    have h1 : (Uᵀ)ᴴ = (Uᴴ)ᵀ := by ext i j; simp [Matrix.conjTranspose_apply, Matrix.transpose_apply]
    rw [h1, ← Matrix.transpose_mul, hU_mul, Matrix.transpose_one]
  have hM_hmul : Mᴴ * M = 1 := by
    calc Mᴴ * M = Uᴴ * ((Uᵀ)ᴴ * Uᵀ) * U := by
          simp [M, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = 1 := by rw [hUT_hmul, Matrix.mul_one, hU_hmul]
  have hM_symm : Mᵀ = M := by
    simp [M, Matrix.transpose_mul]
  have hM_det : M.det = 1 := by
    simp [M, Matrix.det_mul, Matrix.det_transpose, hU_det]
  set A : Matrix (Fin 4) (Fin 4) ℝ := M.map Complex.re
  set B : Matrix (Fin 4) (Fin 4) ℝ := M.map Complex.im
  have hM_eq : M = A.map (fun x : ℝ => (x : ℂ)) + Complex.I • B.map (fun x : ℝ => (x : ℂ)) := by
    ext i j
    apply Complex.ext <;> simp [A, B]
  have hA_symm : Aᵀ = A := by
    ext i j
    have h := congrFun (congrFun hM_symm i) j
    simpa [A, Matrix.transpose_apply] using congrArg Complex.re h
  have hB_symm : Bᵀ = B := by
    ext i j
    have h := congrFun (congrFun hM_symm i) j
    simpa [B, Matrix.transpose_apply] using congrArg Complex.im h
  have hM_H : Mᴴ = A.map (fun x : ℝ => (x : ℂ)) - Complex.I • B.map (fun x : ℝ => (x : ℂ)) := by
    ext i j
    have h := congrFun (congrFun hM_symm i) j
    apply Complex.ext
    · simp only [Matrix.conjTranspose_apply, Matrix.sub_apply, Matrix.map_apply, Matrix.smul_apply,
        Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_im, Complex.conj_re]
      have := congrArg Complex.re h
      simp [A, B] at this ⊢; linarith
    · simp only [Matrix.conjTranspose_apply, Matrix.sub_apply, Matrix.map_apply, Matrix.smul_apply,
        Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.conj_im]
      have := congrArg Complex.im h
      simp [A, B] at this ⊢; linarith
  have hAB_comm : A * B = B * A := by
    have hprod : (A.map (fun x : ℝ => (x : ℂ)) - Complex.I • B.map (fun x : ℝ => (x : ℂ))) *
        (A.map (fun x : ℝ => (x : ℂ)) + Complex.I • B.map (fun x : ℝ => (x : ℂ))) = 1 := by
      rw [← hM_H, ← hM_eq, hM_hmul]
    ext i j
    have hij := congrArg Complex.im (congrFun (congrFun hprod i) j)
    have hmul : ((A.map (fun x : ℝ => (x : ℂ)) - Complex.I • B.map (fun x : ℝ => (x : ℂ))) *
        (A.map (fun x : ℝ => (x : ℂ)) + Complex.I • B.map (fun x : ℝ => (x : ℂ)))) i j =
        ((A * A + B * B) i j : ℂ) + Complex.I * ((A * B - B * A) i j : ℂ) := by
      simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.mul_smul, Matrix.smul_mul, ← map_ofReal_mul]
      simp [Matrix.add_apply, Matrix.sub_apply, Matrix.map_apply, Matrix.smul_apply]
      ring_nf
      simp [Complex.I_sq]
    rw [hmul] at hij
    have h1 : ((1 : Matrix (Fin 4) (Fin 4) ℂ) i j).im = 0 := by
      by_cases h : i = j <;> simp [Matrix.one_apply, h]
    rw [h1] at hij
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, zero_mul, one_mul, add_zero, zero_add] at hij
    have hsub : (A * B) i j - (B * A) i j = 0 := hij
    linarith
  have hA_herm : A.IsHermitian := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hA_symm
  have hB_herm : B.IsHermitian := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hB_symm
  let f : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4) := Matrix.toEuclideanLin A
  let g : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4) := Matrix.toEuclideanLin B
  have hf_symm : f.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA_herm
  have hg_symm : g.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hB_herm
  have hfg_comm : f ∘ₗ g = g ∘ₗ f := by
    ext x i
    have h1 : (A * B).mulVec x.ofLp = (B * A).mulVec x.ofLp := by rw [hAB_comm]
    have h2 := congrFun h1 i
    simpa [f, g, Matrix.toLpLin_apply, Matrix.mulVec_mulVec] using h2
  obtain ⟨b, α, β, hb⟩ :=
    exists_common_orthonormalBasis 4 (by simp) f g hf_symm hg_symm hfg_comm
  let O0 : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i j => b i j
  have hO0_mul_T : O0 * O0ᵀ = 1 := by
    ext i j
    have hor := orthonormal_iff_ite.mp b.orthonormal j i
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct] at hor
    simp only [O0, Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply, Matrix.one_apply]
    rw [hor]
    by_cases h : i = j <;> simp [h, eq_comm]
  have hO0_T_mul : O0ᵀ * O0 = 1 := mul_eq_one_comm.mp hO0_mul_T
  have hO0_A : O0 * A * O0ᵀ = Matrix.diagonal α := by
    have hAO : (A * O0ᵀ) = Matrix.of fun k l => α l * b l k := by
      ext k l
      have hmulVec : A.mulVec (WithLp.ofLp (b l)) = α l • WithLp.ofLp (b l) := by
        have h := congrArg WithLp.ofLp (hb l).1
        simpa [f, Matrix.toLpLin_apply] using h
      have h := congrFun hmulVec k
      simpa [O0, Matrix.mul_apply, Matrix.mulVec, dotProduct] using h
    ext i j
    rw [Matrix.mul_assoc, hAO]
    simp only [O0, Matrix.mul_apply, Matrix.of_apply, Matrix.diagonal_apply]
    have hsum_eq : ∑ k : Fin 4, b i k * (α j * b j k) = α j * ∑ k : Fin 4, b i k * b j k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hsum_eq]
    have hor := orthonormal_iff_ite.mp b.orthonormal j i
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct] at hor
    rw [hor]
    by_cases h : i = j <;> simp [h, eq_comm]
  have hO0_B : O0 * B * O0ᵀ = Matrix.diagonal β := by
    have hBO : (B * O0ᵀ) = Matrix.of fun k l => β l * b l k := by
      ext k l
      have hmulVec : B.mulVec (WithLp.ofLp (b l)) = β l • WithLp.ofLp (b l) := by
        have h := congrArg WithLp.ofLp (hb l).2
        simpa [g, Matrix.toLpLin_apply] using h
      have h := congrFun hmulVec k
      simpa [O0, Matrix.mul_apply, Matrix.mulVec, dotProduct] using h
    ext i j
    rw [Matrix.mul_assoc, hBO]
    simp only [O0, Matrix.mul_apply, Matrix.of_apply, Matrix.diagonal_apply]
    have hsum_eq : ∑ k : Fin 4, b i k * (β j * b j k) = β j * ∑ k : Fin 4, b i k * b j k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hsum_eq]
    have hor := orthonormal_iff_ite.mp b.orthonormal j i
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct] at hor
    rw [hor]
    by_cases h : i = j <;> simp [h, eq_comm]
  have hA_diag : A = O0ᵀ * Matrix.diagonal α * O0 := by
    calc A = (O0ᵀ * O0) * A * (O0ᵀ * O0) := by rw [hO0_T_mul, Matrix.one_mul, Matrix.mul_one]
      _ = O0ᵀ * (O0 * A * O0ᵀ) * O0 := by simp [Matrix.mul_assoc]
      _ = O0ᵀ * Matrix.diagonal α * O0 := by rw [hO0_A]
  have hB_diag : B = O0ᵀ * Matrix.diagonal β * O0 := by
    calc B = (O0ᵀ * O0) * B * (O0ᵀ * O0) := by rw [hO0_T_mul, Matrix.one_mul, Matrix.mul_one]
      _ = O0ᵀ * (O0 * B * O0ᵀ) * O0 := by simp [Matrix.mul_assoc]
      _ = O0ᵀ * Matrix.diagonal β * O0 := by rw [hO0_B]
  let lam : Fin 4 → ℂ := fun k => (α k : ℂ) + Complex.I * (β k : ℂ)
  have hO0_det_sq : O0.det * O0.det = 1 := by
    have h := congrArg Matrix.det hO0_mul_T
    simpa [Matrix.det_mul, Matrix.det_transpose] using h
  let S : Matrix (Fin 4) (Fin 4) ℝ :=
    Matrix.diagonal (fun k : Fin 4 => if k = 0 then O0.det else 1)
  have hS_sq : S * S = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases h : i = j
    · subst h
      by_cases h0 : i = 0 <;> simp [h0, hO0_det_sq]
    · simp [h]
  have hS_T : Sᵀ = S := Matrix.diagonal_transpose _
  have hS_det : S.det = O0.det := by
    rw [Matrix.det_diagonal]
    simp [Fin.prod_univ_four]
  let O1t : Matrix (Fin 4) (Fin 4) ℝ := S * O0
  have hO1t_mul_T : O1t * O1tᵀ = 1 := by
    calc O1t * O1tᵀ = S * (O0 * O0ᵀ) * Sᵀ := by simp [O1t, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = S * S := by rw [hO0_mul_T, Matrix.mul_one, hS_T]
      _ = 1 := hS_sq
  have hO1t_det : O1t.det = 1 := by
    rw [show O1t = S * O0 from rfl, Matrix.det_mul, hS_det, hO0_det_sq]
  have hO1t_mem : O1t ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ := by
    refine ⟨?_, hO1t_det⟩
    show O1t ∈ Matrix.unitaryGroup (Fin 4) ℝ
    rw [Matrix.mem_unitaryGroup_iff]
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using hO1t_mul_T
  have hO1t_diag_eq : ∀ d : Fin 4 → ℝ,
      O1tᵀ * Matrix.diagonal d * O1t = O0ᵀ * Matrix.diagonal d * O0 := by
    intro d
    have hSdS : S * Matrix.diagonal d * S = Matrix.diagonal d := by
      rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
      ext i j
      by_cases h : i = j
      · subst h
        by_cases h0 : i = 0 <;> simp [h0]
        ring_nf; rw [show O0.det ^ 2 = 1 by nlinarith [hO0_det_sq]]; ring
      · simp [h]
    calc O1tᵀ * Matrix.diagonal d * O1t
        = O0ᵀ * (Sᵀ * Matrix.diagonal d * S) * O0 := by
            simp [O1t, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = O0ᵀ * Matrix.diagonal d * O0 := by rw [hS_T, hSdS]
  have hM_diag : M = (O1t.map (fun x : ℝ => (x : ℂ)))ᵀ * Matrix.diagonal lam *
      O1t.map (fun x : ℝ => (x : ℂ)) := by
    have hA' : A = O1tᵀ * Matrix.diagonal α * O1t := by rw [hO1t_diag_eq, ← hA_diag]
    have hB' : B = O1tᵀ * Matrix.diagonal β * O1t := by rw [hO1t_diag_eq, ← hB_diag]
    rw [hM_eq, hA', hB']
    simp only [map_ofReal_mul]
    have hT : O1tᵀ.map (fun x : ℝ => (x : ℂ)) = (O1t.map (fun x : ℝ => (x : ℂ)))ᵀ := rfl
    rw [hT]
    have hsmul : Complex.I • ((O1t.map (fun x : ℝ => (x : ℂ)))ᵀ *
        (Matrix.diagonal β).map (fun x : ℝ => (x : ℂ)) * O1t.map (fun x : ℝ => (x : ℂ))) =
        (O1t.map (fun x : ℝ => (x : ℂ)))ᵀ *
          (Complex.I • (Matrix.diagonal β).map (fun x : ℝ => (x : ℂ))) *
          O1t.map (fun x : ℝ => (x : ℂ)) := by
      simp [Matrix.mul_smul, Matrix.smul_mul]
    rw [hsmul, ← Matrix.add_mul, ← Matrix.mul_add]
    congr 2
    ext i j
    by_cases h : i = j <;> simp [lam, h]
  have hO1c_T_mul : (O1t.map (fun x : ℝ => (x : ℂ)))ᵀ * O1t.map (fun x : ℝ => (x : ℂ)) = 1 := by
    have hTmul : O1tᵀ * O1t = 1 := mul_eq_one_comm.mp hO1t_mul_T
    have hT : O1tᵀ.map (fun x : ℝ => (x : ℂ)) = (O1t.map (fun x : ℝ => (x : ℂ)))ᵀ := rfl
    rw [← hT, ← map_ofReal_mul, hTmul, map_ofReal_one]
  have hO1c_mul_T : O1t.map (fun x : ℝ => (x : ℂ)) * (O1t.map (fun x : ℝ => (x : ℂ)))ᵀ = 1 := by
    have hT : O1tᵀ.map (fun x : ℝ => (x : ℂ)) = (O1t.map (fun x : ℝ => (x : ℂ)))ᵀ := rfl
    rw [← hT, ← map_ofReal_mul, hO1t_mul_T, map_ofReal_one]
  have hO1c_H : (O1t.map (fun x : ℝ => (x : ℂ)))ᴴ = (O1t.map (fun x : ℝ => (x : ℂ)))ᵀ := by
    ext i j; simp [Matrix.conjTranspose_apply, Matrix.transpose_apply]
  have hlam_norm : ∀ k, ‖lam k‖ = 1 := by
    have hD_unit : (Matrix.diagonal lam)ᴴ * Matrix.diagonal lam = 1 := by
      set Oc := O1t.map (fun x : ℝ => (x : ℂ))
      have h := congrArg (fun X => Oc * X * Ocᵀ) hM_hmul
      rw [Matrix.mul_one, hO1c_mul_T] at h
      have h1 : Oc * (Mᴴ * M) * Ocᵀ = (Matrix.diagonal lam)ᴴ * Matrix.diagonal lam := by
        rw [hM_diag]
        have hO1TH : (Ocᵀ)ᴴ = Oc := by
          rw [← hO1c_H, Matrix.conjTranspose_conjTranspose]
        calc Oc * ((Ocᵀ * Matrix.diagonal lam * Oc)ᴴ * (Ocᵀ * Matrix.diagonal lam * Oc)) * Ocᵀ
            = (Oc * Ocᵀ) * (Matrix.diagonal lam)ᴴ * (Oc * Ocᵀ) * Matrix.diagonal lam * (Oc * Ocᵀ) := by
                simp only [Matrix.conjTranspose_mul, hO1c_H, hO1TH, Matrix.mul_assoc]
          _ = (Matrix.diagonal lam)ᴴ * Matrix.diagonal lam := by
                rw [hO1c_mul_T]; simp
      rw [h1] at h
      exact h
    intro k
    have hk := congrFun (congrFun hD_unit k) k
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply,
      Matrix.one_apply_eq] at hk
    have hmul : lam k * star (lam k) = 1 := by
      rw [mul_comm]
      simpa [Finset.sum_ite_eq'] using hk
    have hnsq : ‖lam k‖ ^ 2 = 1 := by
      rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow] at hmul
      exact Complex.ofReal_injective (by simpa using hmul)
    nlinarith [norm_nonneg (lam k)]
  let eps0 : Fin 4 → ℝ := fun k => Complex.arg (lam k) / 2
  have hlam_exp : ∀ k, Complex.exp (2 * (eps0 k : ℂ) * Complex.I) = lam k := by
    intro k
    have h2 : 2 * (eps0 k : ℂ) * Complex.I = (Complex.arg (lam k) : ℂ) * Complex.I := by
      simp only [eps0]; push_cast; ring
    rw [h2]
    have hnorm := hlam_norm k
    have h := Complex.norm_mul_exp_arg_mul_I (lam k)
    rw [hnorm, Complex.ofReal_one, one_mul] at h
    exact h
  have hdet_exp : Complex.exp (2 * ((∑ k : Fin 4, eps0 k : ℝ) : ℂ) * Complex.I) = 1 := by
    have hO1c_det : (O1t.map (fun x : ℝ => (x : ℂ))).det = 1 := by
      have h := (RingHom.map_det Complex.ofRealHom O1t).symm
      have h' : (O1t.map (fun x : ℝ => (x : ℂ))).det = Complex.ofRealHom O1t.det := h
      rw [h', hO1t_det]; simp
    have h1 : (Matrix.diagonal lam).det = 1 := by
      have hd := congrArg Matrix.det hM_diag
      rw [hM_det, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hO1c_det] at hd
      simpa using hd.symm
    rw [Matrix.det_diagonal] at h1
    have h2 : ∏ k : Fin 4, lam k = Complex.exp (∑ k : Fin 4, 2 * (eps0 k : ℂ) * Complex.I) := by
      rw [Complex.exp_sum]
      exact Finset.prod_congr rfl fun k _ => (hlam_exp k).symm
    rw [h2] at h1
    have h3 : (∑ k : Fin 4, 2 * (eps0 k : ℂ) * Complex.I) =
        2 * ((∑ k : Fin 4, eps0 k : ℝ) : ℂ) * Complex.I := by
      rw [Complex.ofReal_sum, Finset.mul_sum, Finset.sum_mul]
    rw [← h3]
    exact h1
  obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp hdet_exp
  have hsum_eq : ∑ k : Fin 4, eps0 k = (m : ℝ) * Real.pi := by
    have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    have h2 : (2 * ((∑ k : Fin 4, eps0 k : ℝ) : ℂ)) = (m : ℂ) * (2 * Real.pi) := by
      apply mul_right_cancel₀ hI
      calc 2 * ((∑ k : Fin 4, eps0 k : ℝ) : ℂ) * Complex.I
          = (m : ℂ) * (2 * Real.pi * Complex.I) := hm
        _ = (m : ℂ) * (2 * Real.pi) * Complex.I := by ring
    have hre := congrArg Complex.re h2
    simp at hre
    linarith
  let eps : Fin 4 → ℝ := fun k => if k = 0 then eps0 0 - (m : ℝ) * Real.pi else eps0 k
  refine ⟨O1t, hO1t_mem, eps, ?_, ?_⟩
  · have hsum_split : ∑ k : Fin 4, eps k = (∑ k : Fin 4, eps0 k) - (m : ℝ) * Real.pi := by
      simp [eps, Fin.sum_univ_four]; ring
    rw [hsum_split, hsum_eq, sub_self]
  · rw [hM_diag]
    congr 2
    ext i j
    by_cases h : i = j
    · subst h
      simp only [Matrix.diagonal_apply_eq]
      rw [← hlam_exp i]
      by_cases hi : i = 0
      · subst hi
        simp only [eps, ite_true]
        rw [show 2 * ((eps0 0 - (m : ℝ) * Real.pi : ℝ) : ℂ) * Complex.I =
            2 * (eps0 0 : ℂ) * Complex.I + ((-m : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by
          push_cast; ring]
        rw [Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
      · simp [eps, hi]
    · simp [h]
