-- Prove2me | solution 1 for ShendeQSD.Synthesis.two_qubit_three_cnot
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-17T18:43:57.451395+00:00
-- url     : https://prove2.me/submissions/53c3ba39-a384-42d3-ad42-9414cce1b1df

import Definitions.hex_09.hex_6c.Def_ShendeQSD_Synthesis_cnotCount
import Definitions.hex_cc.hex_c4.Def_ShendeQSD_Synthesis_ry
import Definitions.hex_d5.hex_1b.Def_ShendeQSD_Synthesis_rz

open scoped Matrix Kronecker
open QAlgorithms ShendeQSD.Synthesis

namespace SolTwoQubitThreeCnot

/-! ### Part 1: Basic utilities, Magic Basis, and KAK decomposition of `SU(4)` -/

private lemma sqrt2_sq_complex : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num

private lemma sqrt2_inv_sq_complex : (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) ^ 2 = (1 / 2 : ℂ) := by
  rw [inv_pow, sqrt2_sq_complex]; norm_num

private lemma sqrt2_ne_zero_complex : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
  exact_mod_cast (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)).ne'

private lemma mat_mul_eq_one_comm {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]
    {A B : Matrix ι ι K} (h : A * B = 1) : B * A = 1 := by
  have hdet : A.det ≠ 0 := by
    intro h0
    have h1 := congrArg Matrix.det h
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at h1
    exact zero_ne_one h1
  have hu : IsUnit A.det := isUnit_iff_ne_zero.mpr hdet
  have hinv : A⁻¹ = B := Matrix.inv_eq_right_inv h
  rw [← hinv]
  exact Matrix.nonsing_inv_mul A hu

private lemma map_ofReal_mul {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    (A * B).map Complex.ofReal = A.map Complex.ofReal * B.map Complex.ofReal := by
  ext i j
  simp only [Matrix.map_apply, Matrix.mul_apply, Complex.ofReal_sum, Complex.ofReal_mul]

private lemma det_map_ofReal {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    (A.map Complex.ofReal).det = (A.det : ℂ) := by
  have h : A.map Complex.ofReal = Complex.ofRealHom.mapMatrix A := rfl
  rw [h, ← RingHom.map_det]
  rfl

private noncomputable def magicM : Matrix (Bool × Bool) (Fin 4) ℂ :=
  let r : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
  Matrix.of fun p k =>
    match p, k.val with
    | (false, false), 0 => r
    | (true, true), 0 => r
    | (false, true), 1 => r * Complex.I
    | (true, false), 1 => r * Complex.I
    | (false, true), 2 => r
    | (true, false), 2 => -r
    | (false, false), 3 => r * Complex.I
    | (true, true), 3 => -(r * Complex.I)
    | _, _ => 0

private lemma magicM_conjTranspose_mul : magicMᴴ * magicM = 1 := by
  have h2i := sqrt2_inv_sq_complex
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp [magicM, Matrix.mul_apply, Fintype.sum_prod_type];
     try (ring_nf; simp only [h2i, Complex.I_sq]; ring))

private lemma magicM_mul_conjTranspose : magicM * magicMᴴ = 1 := by
  have h2i := sqrt2_inv_sq_complex
  ext ⟨a, b⟩ ⟨c, d⟩
  cases a <;> cases b <;> cases c <;> cases d <;>
    (simp [magicM, Matrix.mul_apply, Fin.sum_univ_four];
     try (ring_nf; simp only [h2i, Complex.I_sq]; ring))

private def pairEquivFin4 : (Bool × Bool) ≃ Fin 4 where
  toFun
    | (false, false) => 0
    | (false, true) => 1
    | (true, false) => 2
    | (true, true) => 3
  invFun
    | 0 => (false, false)
    | 1 => (false, true)
    | 2 => (true, false)
    | 3 => (true, true)
  left_inv p := by rcases p with ⟨a, b⟩; cases a <;> cases b <;> rfl
  right_inv k := by fin_cases k <;> rfl

private lemma det_magicM_conj (W : Matrix (Bool × Bool) (Bool × Bool) ℂ) :
    (magicMᴴ * W * magicM).det = W.det := by
  let M' : Matrix (Fin 4) (Fin 4) ℂ := magicM.submatrix pairEquivFin4.symm id
  let W' : Matrix (Fin 4) (Fin 4) ℂ := W.submatrix pairEquivFin4.symm pairEquivFin4.symm
  have hsub : magicMᴴ * W * magicM = M'ᴴ * W' * M' := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, M', W', Matrix.submatrix_apply, id_eq]
    rw [← Fintype.sum_equiv pairEquivFin4.symm _ _ (fun _ => rfl)]
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    exact (Fintype.sum_equiv pairEquivFin4.symm _ _ (fun _ => rfl)).symm
  have hM' : M'ᴴ * M' = 1 := by
    have h1 := magicM_conjTranspose_mul
    ext i j
    have hij := congrFun (congrFun h1 i) j
    simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, M', Matrix.submatrix_apply, id_eq,
      ← Fintype.sum_equiv pairEquivFin4.symm _ _ (fun _ => rfl)] using hij
  rw [hsub, Matrix.det_mul, Matrix.det_mul, mul_right_comm M'ᴴ.det W'.det M'.det,
    ← Matrix.det_mul, hM', Matrix.det_one, one_mul]
  exact Matrix.det_submatrix_equiv_self pairEquivFin4.symm W

private lemma det_mem_unitary_norm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ) :
    ‖U.det‖ = 1 := by
  have h1 : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  have hdet := congrArg Matrix.det h1
  rw [Matrix.det_mul, Matrix.det_conjTranspose, Matrix.det_one] at hdet
  have hsq : ‖U.det‖ ^ 2 = 1 := by
    have := congrArg Complex.re hdet
    rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re,
      Complex.one_re] at this
    exact this
  have hnonneg : 0 ≤ ‖U.det‖ := norm_nonneg _
  nlinarith

private lemma exists_common_eigenvector_aux {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (f g : E →ₗ[ℝ] E) (hf : f.IsSymmetric) (hg : g.IsSymmetric) (hfg : f ∘ₗ g = g ∘ₗ f)
    (hpos : 0 < Module.finrank ℝ E) :
    ∃ (v : E) (α β : ℝ), ‖v‖ = 1 ∧ f v = α • v ∧ g v = β • v := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos hpos
  let b := hf.eigenvectorBasis (rfl : Module.finrank ℝ E = Module.finrank ℝ E)
  let i0 : Fin (Module.finrank ℝ E) := ⟨0, hpos⟩
  let α : ℝ := hf.eigenvalues (rfl : Module.finrank ℝ E = Module.finrank ℝ E) i0
  let W : Submodule ℝ E := LinearMap.ker (f - α • LinearMap.id)
  have hv0_mem : b i0 ∈ W := by
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply]
    dsimp only [b, α]
    rw [hf.apply_eigenvectorBasis]
    exact sub_self _
  have hv0_ne : (b i0 : E) ≠ 0 := b.orthonormal.ne_zero i0
  have hW_nt : Nontrivial W := ⟨⟨⟨b i0, hv0_mem⟩, 0, fun h => hv0_ne (congrArg Subtype.val h)⟩⟩
  have hW_pos : 0 < Module.finrank ℝ W := Module.finrank_pos
  have hgW : ∀ x ∈ W, g x ∈ W := by
    intro x hx
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
      sub_eq_zero] at hx ⊢
    have hcom : f (g x) = g (f x) := congrArg (fun T => T x) hfg
    rw [hcom, hx, map_smul]
  let gW : W →ₗ[ℝ] W := g.restrict hgW
  have hgW_symm : gW.IsSymmetric := fun x y => hg x.1 y.1
  let bW := hgW_symm.eigenvectorBasis (rfl : Module.finrank ℝ W = Module.finrank ℝ W)
  let j0 : Fin (Module.finrank ℝ W) := ⟨0, hW_pos⟩
  let β : ℝ := hgW_symm.eigenvalues (rfl : Module.finrank ℝ W = Module.finrank ℝ W) j0
  let vW : W := bW j0
  refine ⟨vW.1, α, β, ?_, ?_, ?_⟩
  · exact bW.orthonormal.1 j0
  · have hmem := vW.2
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
      sub_eq_zero] at hmem
    exact hmem
  · have hgv := hgW_symm.apply_eigenvectorBasis (rfl : Module.finrank ℝ W = Module.finrank ℝ W) j0
    exact congrArg Subtype.val hgv

private lemma exists_joint_orthonormal_eigenbasis :
    ∀ (k : ℕ) {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E],
      Module.finrank ℝ E = k →
      ∀ (f g : E →ₗ[ℝ] E), f.IsSymmetric → g.IsSymmetric → f ∘ₗ g = g ∘ₗ f →
      ∃ (b : OrthonormalBasis (Fin k) ℝ E) (α β : Fin k → ℝ),
        ∀ i, f (b i) = α i • b i ∧ g (b i) = β i • b i
  | 0, E, _, _, _, hk, f, g, _, _, _ => by
      have : Subsingleton E := Module.finrank_zero_iff.mp hk
      let b : OrthonormalBasis (Fin 0) ℝ E :=
        OrthonormalBasis.mk (v := Fin.elim0)
          (by rw [orthonormal_iff_ite]; intro i; exact Fin.elim0 i)
          (by intro x _; rw [Subsingleton.elim x 0]; exact Submodule.zero_mem _)
      exact ⟨b, Fin.elim0, Fin.elim0, fun i => Fin.elim0 i⟩
  | k + 1, E, _, _, _, hk, f, g, hf, hg, hfg => by
      obtain ⟨v, α₀, β₀, hv_norm, hfv, hgv⟩ :=
        exists_common_eigenvector_aux f g hf hg hfg (by omega)
      let L : Submodule ℝ E := Submodule.span ℝ {v}
      let U : Submodule ℝ E := Lᗮ
      have hv_ne : v ≠ 0 := by intro h; rw [h, norm_zero] at hv_norm; norm_num at hv_norm
      have hL_dim : Module.finrank ℝ L = 1 := finrank_span_singleton hv_ne
      have hU_dim : Module.finrank ℝ U = k := by
        have hadd := Submodule.finrank_add_finrank_orthogonal L
        dsimp only [U]
        omega
      have hfU : ∀ x ∈ U, f x ∈ U := by
        intro x hx
        rw [Submodule.mem_orthogonal] at hx ⊢
        intro y hy
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
        rw [← hf (c • v) x, map_smul, hfv, inner_smul_left, inner_smul_left,
          hx v (Submodule.subset_span (Set.mem_singleton v))]
        simp
      have hgU : ∀ x ∈ U, g x ∈ U := by
        intro x hx
        rw [Submodule.mem_orthogonal] at hx ⊢
        intro y hy
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
        rw [← hg (c • v) x, map_smul, hgv, inner_smul_left, inner_smul_left,
          hx v (Submodule.subset_span (Set.mem_singleton v))]
        simp
      let fU : U →ₗ[ℝ] U := f.restrict hfU
      let gU : U →ₗ[ℝ] U := g.restrict hgU
      have hfU_symm : fU.IsSymmetric := fun x y => hf x.1 y.1
      have hgU_symm : gU.IsSymmetric := fun x y => hg x.1 y.1
      have hfgU : fU ∘ₗ gU = gU ∘ₗ fU := by
        ext x; exact congrArg (fun T => T x.1) hfg
      obtain ⟨bU, αU, βU, hbU⟩ :=
        exists_joint_orthonormal_eigenbasis k hU_dim fU gU hfU_symm hgU_symm hfgU
      let vecs : Fin (k + 1) → E := Fin.cons v (fun i => (bU i : E))
      have hvecs_orth : Orthonormal ℝ vecs := by
        rw [orthonormal_iff_ite]
        intro i j
        refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
        · simp [vecs, hv_norm]
        · simp only [vecs, Fin.cons_zero, Fin.cons_succ, (Fin.succ_ne_zero j').symm, ↓reduceIte]
          exact (bU j').2 v (Submodule.subset_span (Set.mem_singleton v))
        · simp only [vecs, Fin.cons_zero, Fin.cons_succ, Fin.succ_ne_zero, ↓reduceIte]
          rw [real_inner_comm]
          exact (bU i').2 v (Submodule.subset_span (Set.mem_singleton v))
        · simp only [vecs, Fin.cons_succ, Fin.succ_inj]
          exact (orthonormal_iff_ite.mp bU.orthonormal) i' j'
      have hvecs_span : ⊤ ≤ Submodule.span ℝ (Set.range vecs) := by
        intro x _
        let c : ℝ := @inner ℝ E _ v x
        let xU : E := x - c • v
        have hxU : xU ∈ U := by
          rw [Submodule.mem_orthogonal]
          intro y hy
          obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hy
          rw [inner_smul_left, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq,
            hv_norm]
          dsimp only [c]; ring
        have hdecomp : x = c • v + xU := by simp [xU]
        rw [hdecomp]
        refine Submodule.add_mem _ (Submodule.smul_mem _ c
          (Submodule.subset_span ⟨0, rfl⟩)) ?_
        have hsum : (⟨xU, hxU⟩ : U) = ∑ i : Fin k, (bU.repr ⟨xU, hxU⟩ i) • bU i :=
          (bU.sum_repr ⟨xU, hxU⟩).symm
        have hsumE : xU = ∑ i : Fin k, (bU.repr ⟨xU, hxU⟩ i) • (bU i : E) := by
          have := congrArg Subtype.val hsum
          simpa using this
        rw [hsumE]
        refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
          (Submodule.subset_span ⟨i.succ, rfl⟩)
      let b : OrthonormalBasis (Fin (k + 1)) ℝ E :=
        OrthonormalBasis.mk hvecs_orth hvecs_span
      refine ⟨b, Fin.cons α₀ αU, Fin.cons β₀ βU, fun i => ?_⟩
      refine Fin.cases ?_ (fun i' => ?_) i
      · simp [b, OrthonormalBasis.coe_mk, vecs, hfv, hgv]
      · simp only [b, OrthonormalBasis.coe_mk, vecs, Fin.cons_succ]
        exact ⟨congrArg Subtype.val (hbU i').1, congrArg Subtype.val (hbU i').2⟩

private lemma real_orth_diag_symm_unitary (S : Matrix (Fin 4) (Fin 4) ℂ)
    (hS_symm : Sᵀ = S) (hS_u : S ∈ Matrix.unitaryGroup (Fin 4) ℂ) :
    ∃ (O : Matrix (Fin 4) (Fin 4) ℝ) (lam : Fin 4 → ℂ),
      Oᵀ * O = 1 ∧ O.det = 1 ∧
      (∀ i, ‖lam i‖ = 1) ∧
      S = (O.map Complex.ofReal)ᵀ * Matrix.diagonal lam * (O.map Complex.ofReal) := by
  let A : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i j => (S i j).re
  let B : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i j => (S i j).im
  have hS_decomp : S = A.map Complex.ofReal + Complex.I • B.map Complex.ofReal := by
    ext i j
    simp [A, B, Complex.re_add_im, mul_comm Complex.I]
  have hA_symm : Aᵀ = A := by
    ext i j; have := congrFun (congrFun hS_symm i) j
    simpa [A] using congrArg Complex.re this
  have hB_symm : Bᵀ = B := by
    ext i j; have := congrFun (congrFun hS_symm i) j
    simpa [B] using congrArg Complex.im this
  have hAB_comm : A * B = B * A := by
    have hSu : Sᴴ * S = 1 := Matrix.mem_unitaryGroup_iff'.mp hS_u
    have hSconj : Sᴴ = A.map Complex.ofReal - Complex.I • B.map Complex.ofReal := by
      ext i j
      have hsym := congrFun (congrFun hS_symm i) j
      simp only [Matrix.conjTranspose_apply, Matrix.sub_apply, Matrix.map_apply, Matrix.smul_apply,
        smul_eq_mul, A, B, Matrix.of_apply, Complex.star_def]
      have hre : (S j i).re = (S i j).re := congrArg Complex.re hsym
      have him : (S j i).im = (S i j).im := congrArg Complex.im hsym
      apply Complex.ext <;> simp [hre, him]
    have h1 := congrArg (fun M => Matrix.of fun i j => (M i j).im) hSu
    have him0 : ∀ i j, ((Sᴴ * S) i j).im = (A * B - B * A) i j := by
      intro i j
      rw [hSconj, hS_decomp]
      simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.map_apply,
        Matrix.smul_apply, smul_eq_mul, Complex.im_sum]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [Complex.mul_im, Complex.mul_re]
      ring
    ext i j
    have h0 : ((1 : Matrix (Fin 4) (Fin 4) ℂ) i j).im = 0 := by
      by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
    have hij := congrFun (congrFun h1 i) j
    simp only [Matrix.of_apply, him0, h0] at hij
    exact sub_eq_zero.mp hij
  let e : EuclideanSpace ℝ (Fin 4) ≃ₗ[ℝ] (Fin 4 → ℝ) := EuclideanSpace.equiv (Fin 4) ℝ
  let f : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4) :=
    e.symm.toLinearMap ∘ₗ A.mulVecLin ∘ₗ e.toLinearMap
  let g : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4) :=
    e.symm.toLinearMap ∘ₗ B.mulVecLin ∘ₗ e.toLinearMap
  have hf_app : ∀ (x : EuclideanSpace ℝ (Fin 4)) (i : Fin 4),
      (f x).ofLp i = ∑ j : Fin 4, A i j * x.ofLp j := fun _ _ => rfl
  have hg_app : ∀ (x : EuclideanSpace ℝ (Fin 4)) (i : Fin 4),
      (g x).ofLp i = ∑ j : Fin 4, B i j * x.ofLp j := fun _ _ => rfl
  have hf_symm : f.IsSymmetric := by
    intro x y
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, hf_app]
    have hsum : ∀ (M : Matrix (Fin 4) (Fin 4) ℝ),
        ∑ i : Fin 4, y.ofLp i * (∑ j : Fin 4, M i j * x.ofLp j) =
        ∑ j : Fin 4, (∑ i : Fin 4, Mᵀ j i * y.ofLp i) * x.ofLp j := by
      intro M
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
      simp [Matrix.transpose_apply]; ring
    rw [hsum A, hA_symm]
  have hg_symm : g.IsSymmetric := by
    intro x y
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, hg_app]
    have hsum : ∀ (M : Matrix (Fin 4) (Fin 4) ℝ),
        ∑ i : Fin 4, y.ofLp i * (∑ j : Fin 4, M i j * x.ofLp j) =
        ∑ j : Fin 4, (∑ i : Fin 4, Mᵀ j i * y.ofLp i) * x.ofLp j := by
      intro M
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
      simp [Matrix.transpose_apply]; ring
    rw [hsum B, hB_symm]
  have hfg : f ∘ₗ g = g ∘ₗ f := by
    ext x i
    change (A *ᵥ (B *ᵥ x.ofLp)) i = (B *ᵥ (A *ᵥ x.ofLp)) i
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hAB_comm]
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 4 := by
    simp [finrank_euclideanSpace]
  obtain ⟨b, α, β, hb⟩ := exists_joint_orthonormal_eigenbasis 4 hdim f g hf_symm hg_symm hfg
  let Q0 : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i j => b j i
  have hQ0_orth : Q0ᵀ * Q0 = 1 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Q0, Matrix.of_apply, Matrix.one_apply]
    have := (orthonormal_iff_ite.mp b.orthonormal) i j
    rw [EuclideanSpace.inner_eq_star_dotProduct] at this
    simpa [dotProduct, mul_comm] using this
  have hQ0_det_sq : Q0.det ^ 2 = 1 := by
    have h := congrArg Matrix.det hQ0_orth
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
    linarith [sq Q0.det]
  let sgn : Fin 4 → ℝ := fun j => if j = 0 ∧ Q0.det = -1 then -1 else 1
  let Q : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i j => sgn j * Q0 i j
  have hQ_eq : Q = Q0 * Matrix.diagonal sgn := by
    ext i j; simp [Q, Matrix.mul_diagonal, mul_comm]
  have hQ_orth : Qᵀ * Q = 1 := by
    rw [hQ_eq, Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc,
      ← Matrix.mul_assoc Q0ᵀ, hQ0_orth, Matrix.one_mul, Matrix.diagonal_mul_diagonal]
    ext i j
    simp only [Matrix.diagonal_apply, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte, sgn]; split_ifs <;> norm_num
    · simp [hij]
  have hQ_det : Q.det = 1 := by
    rw [hQ_eq, Matrix.det_mul, Matrix.det_diagonal, Fin.prod_univ_four]
    have hcases : Q0.det = 1 ∨ Q0.det = -1 := sq_eq_one_iff.mp hQ0_det_sq
    rcases hcases with h1 | h1 <;> simp [sgn, h1] <;> norm_num
  let O : Matrix (Fin 4) (Fin 4) ℝ := Qᵀ
  have hO_orth : Oᵀ * O = 1 := by
    dsimp only [O]; rw [Matrix.transpose_transpose]
    exact mat_mul_eq_one_comm hQ_orth
  have hO_det : O.det = 1 := by simp [O, hQ_det]
  have hAQ : A * Q = Q * Matrix.diagonal α := by
    ext i j
    have hfj : ∑ k : Fin 4, A i k * (b j).ofLp k = α j * (b j).ofLp i := by
      have h := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v.ofLp i) (hb j).1
      simpa [hf_app] using h
    rw [Matrix.mul_diagonal]
    simp only [Matrix.mul_apply, Q, Q0, Matrix.of_apply]
    calc ∑ k : Fin 4, A i k * (sgn j * (b j).ofLp k)
        = sgn j * ∑ k : Fin 4, A i k * (b j).ofLp k := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
      _ = sgn j * (α j * (b j).ofLp i) := by rw [hfj]
      _ = sgn j * (b j).ofLp i * α j := by ring
  have hBQ : B * Q = Q * Matrix.diagonal β := by
    ext i j
    have hgj : ∑ k : Fin 4, B i k * (b j).ofLp k = β j * (b j).ofLp i := by
      have h := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v.ofLp i) (hb j).2
      simpa [hg_app] using h
    rw [Matrix.mul_diagonal]
    simp only [Matrix.mul_apply, Q, Q0, Matrix.of_apply]
    calc ∑ k : Fin 4, B i k * (sgn j * (b j).ofLp k)
        = sgn j * ∑ k : Fin 4, B i k * (b j).ofLp k := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
      _ = sgn j * (β j * (b j).ofLp i) := by rw [hgj]
      _ = sgn j * (b j).ofLp i * β j := by ring
  let lam : Fin 4 → ℂ := fun j => (α j : ℂ) + Complex.I * (β j : ℂ)
  have hSQ : S * Q.map Complex.ofReal = Q.map Complex.ofReal * Matrix.diagonal lam := by
    rw [hS_decomp, Matrix.add_mul, Matrix.smul_mul, ← map_ofReal_mul, ← map_ofReal_mul,
      hAQ, hBQ, map_ofReal_mul, map_ofReal_mul, ← Matrix.mul_smul, ← Matrix.mul_add]
    congr 1
    ext i j
    by_cases hij : i = j <;> simp [Matrix.diagonal_apply, hij, lam]
  have hQ_mul_Qt : Q.map Complex.ofReal * (Q.map Complex.ofReal)ᵀ = 1 := by
    have h1 : Q * Qᵀ = 1 := mat_mul_eq_one_comm hQ_orth
    have h2 : (Q.map Complex.ofReal)ᵀ = Qᵀ.map Complex.ofReal := by ext i j; rfl
    rw [h2, ← map_ofReal_mul, h1]
    ext i j; by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  have hQt_mul_Q : (Q.map Complex.ofReal)ᵀ * Q.map Complex.ofReal = 1 := by
    have h2 : (Q.map Complex.ofReal)ᵀ = Qᵀ.map Complex.ofReal := by ext i j; rfl
    rw [h2, ← map_ofReal_mul, hQ_orth]
    ext i j; by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  have hS_eq : S = (O.map Complex.ofReal)ᵀ * Matrix.diagonal lam * (O.map Complex.ofReal) := by
    have hO_map : O.map Complex.ofReal = (Q.map Complex.ofReal)ᵀ := by ext i j; rfl
    rw [hO_map, Matrix.transpose_transpose]
    calc S = S * (Q.map Complex.ofReal * (Q.map Complex.ofReal)ᵀ) := by rw [hQ_mul_Qt, Matrix.mul_one]
      _ = (S * Q.map Complex.ofReal) * (Q.map Complex.ofReal)ᵀ := by rw [Matrix.mul_assoc]
      _ = Q.map Complex.ofReal * Matrix.diagonal lam * (Q.map Complex.ofReal)ᵀ := by rw [hSQ]
  have hlam_norm : ∀ i, ‖lam i‖ = 1 := by
    have hSu : Sᴴ * S = 1 := Matrix.mem_unitaryGroup_iff'.mp hS_u
    have hQ_star : (Q.map Complex.ofReal)ᴴ = (Q.map Complex.ofReal)ᵀ := by
      ext i j; simp [Matrix.conjTranspose_apply, Matrix.transpose_apply]
    have hdiag_u : (Matrix.diagonal lam)ᴴ * Matrix.diagonal lam = 1 := by
      calc (Matrix.diagonal lam)ᴴ * Matrix.diagonal lam
          = ((Q.map Complex.ofReal)ᴴ * S * Q.map Complex.ofReal)ᴴ *
              ((Q.map Complex.ofReal)ᴴ * S * Q.map Complex.ofReal) := by
              have hD : (Q.map Complex.ofReal)ᴴ * S * Q.map Complex.ofReal = Matrix.diagonal lam := by
                rw [hQ_star, Matrix.mul_assoc, hSQ, ← Matrix.mul_assoc, hQt_mul_Q, Matrix.one_mul]
              rw [hD]
        _ = (Q.map Complex.ofReal)ᴴ * Sᴴ * (Q.map Complex.ofReal * (Q.map Complex.ofReal)ᴴ) *
              S * Q.map Complex.ofReal := by
              simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
        _ = (Q.map Complex.ofReal)ᴴ * (Sᴴ * S) * Q.map Complex.ofReal := by
              rw [hQ_star, hQ_mul_Qt, Matrix.mul_one]
              simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hSu, Matrix.mul_one, hQ_star, hQt_mul_Q]
    intro i
    have hi := congrFun (congrFun hdiag_u i) i
    simp only [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply,
      Matrix.one_apply, ↓reduceIte, Pi.star_apply, Complex.star_def, Complex.conj_mul'] at hi
    have hsq : ‖lam i‖ ^ 2 = 1 := by exact_mod_cast hi
    have hnn : 0 ≤ ‖lam i‖ := norm_nonneg _
    nlinarith
  exact ⟨O, lam, hO_orth, hO_det, hlam_norm, hS_eq⟩

private def matOfVec (x : Fin 4 → ℝ) : Matrix Bool Bool ℂ :=
  Matrix.of fun a b =>
    match a, b with
    | false, false => (x 0 : ℂ) + (x 3 : ℂ) * Complex.I
    | false, true => (x 2 : ℂ) + (x 1 : ℂ) * Complex.I
    | true, false => -(x 2 : ℂ) + (x 1 : ℂ) * Complex.I
    | true, true => (x 0 : ℂ) - (x 3 : ℂ) * Complex.I

private lemma matOfVec_eq_magicM (x : Fin 4 → ℝ) (a b : Bool) :
    matOfVec x a b = ((Real.sqrt 2 : ℝ) : ℂ) * (magicM.mulVec (fun k => (x k : ℂ))) (a, b) := by
  have hne := sqrt2_ne_zero_complex
  cases a <;> cases b <;>
    (simp [matOfVec, magicM, Matrix.mulVec, dotProduct, Fin.sum_univ_four];
     field_simp [hne]; try ring)

private lemma matOfVec_unitary {v : Fin 4 → ℝ} (hv : ∑ i : Fin 4, v i ^ 2 = 1) :
    matOfVec v ∈ Matrix.unitaryGroup Bool ℂ := by
  have hvC : ((v 0 : ℂ) ^ 2 + (v 1 : ℂ) ^ 2 + (v 2 : ℂ) ^ 2 + (v 3 : ℂ) ^ 2) = 1 := by
    have hv' : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 = 1 := by
      simpa [Fin.sum_univ_four] using hv
    exact_mod_cast hv'
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  ext a b
  cases a <;> cases b <;>
    simp only [matOfVec, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      Fintype.sum_bool, Matrix.one_apply, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false,
      Complex.star_def, map_add, map_sub, map_neg, map_mul, Complex.conj_ofReal, Complex.conj_I]
  · linear_combination hvC + (-(v 1 : ℂ) ^ 2 - (v 3 : ℂ) ^ 2) * Complex.I_sq
  · ring_nf
  · ring_nf
  · linear_combination hvC + (-(v 1 : ℂ) ^ 2 - (v 3 : ℂ) ^ 2) * Complex.I_sq

private def householder (v : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j => (if i = j then 1 else 0) - 2 * v i * v j

private lemma householder_symm (v : Fin 4 → ℝ) : (householder v)ᵀ = householder v := by
  ext i j; simp [householder, eq_comm]; ring

private lemma householder_mul_self {v : Fin 4 → ℝ} (hv : ∑ i : Fin 4, v i ^ 2 = 1) :
    householder v * householder v = 1 := by
  ext i j
  simp only [householder, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
  have h1 : ∀ k : Fin 4,
      ((if i = k then (1 : ℝ) else 0) - 2 * v i * v k) *
      ((if k = j then (1 : ℝ) else 0) - 2 * v k * v j) =
      (if i = k then (1 : ℝ) else 0) * (if k = j then (1 : ℝ) else 0) -
      2 * (if i = k then (1 : ℝ) else 0) * (v k * v j) -
      2 * (v i * v k) * (if k = j then (1 : ℝ) else 0) +
      4 * v i * v j * v k ^ 2 := fun k => by ring
  simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hv]
  have hs1 : ∑ k : Fin 4, (if i = k then (1 : ℝ) else 0) * (if k = j then (1 : ℝ) else 0) =
      if i = j then 1 else 0 := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hk; simp [Ne.symm hk]
    · intro h; exact absurd (Finset.mem_univ i) h
  have hs2 : ∑ k : Fin 4, 2 * (if i = k then (1 : ℝ) else 0) * (v k * v j) = 2 * v i * v j := by
    rw [Finset.sum_eq_single i]
    · simp; ring
    · intro k _ hk; simp [Ne.symm hk]
    · intro h; exact absurd (Finset.mem_univ i) h
  have hs3 : ∑ k : Fin 4, 2 * (v i * v k) * (if k = j then (1 : ℝ) else 0) = 2 * v i * v j := by
    rw [Finset.sum_eq_single j]
    · simp; ring
    · intro k _ hk; simp [hk]
    · intro h; exact absurd (Finset.mem_univ j) h
  rw [hs1, hs2, hs3]
  ring

private lemma householder_det {v : Fin 4 → ℝ} (hv : ∑ i : Fin 4, v i ^ 2 = 1) :
    (householder v).det = -1 := by
  let A : Matrix (Fin 4) (Fin 1) ℝ := Matrix.of fun i _ => -2 * v i
  let B : Matrix (Fin 1) (Fin 4) ℝ := Matrix.of fun _ j => v j
  have hH : householder v = 1 + A * B := by
    ext i j
    simp [householder, A, B, Matrix.mul_apply, Matrix.one_apply, sub_eq_add_neg]
  rw [hH, Matrix.det_one_add_mul_comm]
  have hBA : (1 + B * A : Matrix (Fin 1) (Fin 1) ℝ) 0 0 = -1 := by
    simp only [Matrix.add_apply, Matrix.one_apply, ↓reduceIte, Matrix.mul_apply, A, B,
      Matrix.of_apply]
    have hsum : ∑ k : Fin 4, v k * (-2 * v k) = -2 * ∑ k : Fin 4, v k ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
    rw [hsum, hv]; ring
  rw [Matrix.det_unique]
  exact hBA

private lemma matOfVec_householder {v : Fin 4 → ℝ} (hv : ∑ i : Fin 4, v i ^ 2 = 1) (x : Fin 4 → ℝ) :
    matOfVec ((householder v).mulVec x) = -(matOfVec v * (matOfVec x)ᴴ * matOfVec v) := by
  have hpol : matOfVec v * (matOfVec x)ᴴ + matOfVec x * (matOfVec v)ᴴ =
      ((2 * ∑ i : Fin 4, v i * x i : ℝ) : ℂ) • (1 : Matrix Bool Bool ℂ) := by
    ext a b
    cases a <;> cases b <;>
      simp only [matOfVec, Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fintype.sum_bool,
        Fin.sum_univ_four, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, mul_one, mul_zero,
        Complex.star_def, map_add, map_sub, map_neg, map_mul, Complex.conj_ofReal, Complex.conj_I,
        Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_ofNat] <;>
      (ring_nf; try simp only [Complex.I_sq]; try ring)
  have hvv : (matOfVec v)ᴴ * matOfVec v = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp (matOfVec_unitary hv)
  have hmul : matOfVec v * (matOfVec x)ᴴ * matOfVec v + matOfVec x =
      ((2 * ∑ i : Fin 4, v i * x i : ℝ) : ℂ) • matOfVec v := by
    have h := congrArg (fun M => M * matOfVec v) hpol
    simp only [Matrix.add_mul, Matrix.mul_assoc, hvv, Matrix.mul_one, Matrix.smul_mul,
      Matrix.one_mul] at h
    simpa only [Matrix.mul_assoc] using h
  have hlin : matOfVec ((householder v).mulVec x) =
      matOfVec x - ((2 * ∑ i : Fin 4, v i * x i : ℝ) : ℂ) • matOfVec v := by
    have hvec : ∀ i : Fin 4, ((householder v).mulVec x) i =
        x i - (2 * ∑ k : Fin 4, v k * x k) * v i := by
      intro i
      simp only [Matrix.mulVec, dotProduct, householder, Matrix.of_apply]
      have hsub : ∑ k : Fin 4, ((if i = k then (1 : ℝ) else 0) - 2 * v i * v k) * x k =
          ∑ k : Fin 4, (if i = k then (1 : ℝ) else 0) * x k -
          (2 * ∑ k : Fin 4, v k * x k) * v i := by
        simp only [sub_mul, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul]
        congr 1; refine Finset.sum_congr rfl fun k _ => by ring
      rw [hsub]
      congr 1
      rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hk; simp [Ne.symm hk]
      · intro h; exact absurd (Finset.mem_univ i) h
    ext a b
    cases a <;> cases b <;>
      simp only [matOfVec, Matrix.of_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
        hvec, Complex.ofReal_sub, Complex.ofReal_mul] <;>
      ring
  rw [hlin]
  exact eq_neg_of_add_eq_zero_left (by
    calc matOfVec x - ((2 * ∑ i : Fin 4, v i * x i : ℝ) : ℂ) • matOfVec v +
          matOfVec v * (matOfVec x)ᴴ * matOfVec v
        = (matOfVec v * (matOfVec x)ᴴ * matOfVec v + matOfVec x) -
          ((2 * ∑ i : Fin 4, v i * x i : ℝ) : ℂ) • matOfVec v := by abel
      _ = 0 := sub_eq_zero.mpr hmul)

private lemma householder_step (k : Fin 4) (O : Matrix (Fin 4) (Fin 4) ℝ) (hO : Oᵀ * O = 1)
    (hfix : ∀ j : Fin 4, j < k → ∀ i, O i j = if i = j then 1 else 0) :
    ∃ L : List (Fin 4 → ℝ), (∀ v ∈ L, ∑ i : Fin 4, v i ^ 2 = 1) ∧
      let P : Matrix (Fin 4) (Fin 4) ℝ := (L.map householder).prod * O
      Pᵀ * P = 1 ∧ (∀ j : Fin 4, j ≤ k → ∀ i, P i j = if i = j then 1 else 0) := by
  by_cases heq : ∀ i : Fin 4, O i k = if i = k then 1 else 0
  · refine ⟨[], by simp, ?_, fun j hj i => ?_⟩
    · simpa using hO
    · rcases lt_or_eq_of_le hj with hlt | rfl
      · simpa using hfix j hlt i
      · simpa using heq i
  · let w : Fin 4 → ℝ := fun i => O i k - if i = k then 1 else 0
    have hw_ne : ∑ i : Fin 4, w i ^ 2 ≠ 0 := by
      intro h0
      apply heq
      intro i
      have hsq : w i ^ 2 = 0 := by
        have hle := Finset.single_le_sum (f := fun j => w j ^ 2) (fun j _ => sq_nonneg _)
          (Finset.mem_univ i)
        linarith [sq_nonneg (w i)]
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    have hw_pos : 0 < ∑ i : Fin 4, w i ^ 2 :=
      lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => sq_nonneg _) hw_ne.symm
    let nrm : ℝ := Real.sqrt (∑ i : Fin 4, w i ^ 2)
    have hnrm_pos : 0 < nrm := Real.sqrt_pos.mpr hw_pos
    have hnrm_sq : nrm ^ 2 = ∑ i : Fin 4, w i ^ 2 := Real.sq_sqrt hw_pos.le
    let v : Fin 4 → ℝ := fun i => w i / nrm
    have hv_unit : ∑ i : Fin 4, v i ^ 2 = 1 := by
      simp only [v, div_pow, ← Finset.sum_div, ← hnrm_sq]
      exact div_self (pow_ne_zero 2 hnrm_pos.ne')
    have hOkk_norm : ∑ i : Fin 4, O i k ^ 2 = 1 := by
      have hkk := congrFun (congrFun hO k) k
      simpa [Matrix.mul_apply, Matrix.transpose_apply, sq] using hkk
    have hw_sq_eq : ∑ i : Fin 4, w i ^ 2 = 2 * (1 - O k k) := by
      have h1 : ∑ i : Fin 4, w i ^ 2 =
          ∑ i : Fin 4, O i k ^ 2 - 2 * ∑ i : Fin 4, O i k * (if i = k then 1 else 0) +
          ∑ i : Fin 4, (if i = k then (1 : ℝ) else 0) ^ 2 := by
        have hterm : ∀ i : Fin 4, w i ^ 2 =
            O i k ^ 2 - 2 * (O i k * (if i = k then 1 else 0)) +
            (if i = k then (1 : ℝ) else 0) ^ 2 := fun i => by dsimp only [w]; ring
        simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [h1, hOkk_norm]
      have h2 : ∑ i : Fin 4, O i k * (if i = k then (1 : ℝ) else 0) = O k k := by
        rw [Finset.sum_eq_single k]
        · simp
        · intro i _ hi; simp [hi]
        · intro h; exact absurd (Finset.mem_univ k) h
      have h3 : ∑ i : Fin 4, (if i = k then (1 : ℝ) else 0) ^ 2 = 1 := by
        rw [Finset.sum_eq_single k]
        · simp
        · intro i _ hi; simp [hi]
        · intro h; exact absurd (Finset.mem_univ k) h
      rw [h2, h3]; ring
    have hw_dot_Ok : ∑ i : Fin 4, w i * O i k = 1 - O k k := by
      have h1 : ∑ i : Fin 4, w i * O i k =
          ∑ i : Fin 4, O i k ^ 2 - ∑ i : Fin 4, (if i = k then (1 : ℝ) else 0) * O i k := by
        simp only [w, sub_mul, Finset.sum_sub_distrib, sq]
      rw [h1, hOkk_norm]
      have h2 : ∑ i : Fin 4, (if i = k then (1 : ℝ) else 0) * O i k = O k k := by
        rw [Finset.sum_eq_single k]
        · simp
        · intro i _ hi; simp [hi]
        · intro h; exact absurd (Finset.mem_univ k) h
      rw [h2]
    refine ⟨[v], by simp [hv_unit], ?_, ?_⟩
    · simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
      rw [Matrix.transpose_mul, householder_symm, Matrix.mul_assoc,
        ← Matrix.mul_assoc (householder v), householder_mul_self hv_unit, Matrix.one_mul, hO]
    · intro j hj i
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
        Matrix.mul_apply, householder, Matrix.of_apply]
      rcases lt_or_eq_of_le hj with hlt | hjk
      · have hvj : ∑ m : Fin 4, v m * O m j = 0 := by
          have hjk' : ∑ m : Fin 4, O m k * O m j = 0 := by
            have hkj := congrFun (congrFun hO k) j
            simpa [Matrix.mul_apply, Matrix.transpose_apply, hlt.ne'] using hkj
          have h2 : ∑ m : Fin 4, (if m = k then (1 : ℝ) else 0) * O m j = 0 := by
            rw [Finset.sum_eq_single k]
            · simp [hfix j hlt k, hlt.ne']
            · intro m _ hm; simp [hm]
            · intro h; exact absurd (Finset.mem_univ k) h
          have hwj : ∑ m : Fin 4, w m * O m j = 0 := by
            simp only [w, sub_mul, Finset.sum_sub_distrib, hjk', h2, sub_self]
          calc ∑ m : Fin 4, v m * O m j
              = (∑ m : Fin 4, w m * O m j) / nrm := by
                  simp only [v, div_mul_eq_mul_div, ← Finset.sum_div]
            _ = 0 := by rw [hwj, zero_div]
        calc ∑ m : Fin 4, ((if i = m then (1 : ℝ) else 0) - 2 * v i * v m) * O m j
            = ∑ m : Fin 4, (if i = m then (1 : ℝ) else 0) * O m j -
              2 * v i * ∑ m : Fin 4, v m * O m j := by
                simp only [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
          _ = O i j - 2 * v i * 0 := by
                rw [hvj]
                congr 1
                rw [Finset.sum_eq_single i]
                · simp
                · intro m _ hm; simp [Ne.symm hm]
                · intro h; exact absurd (Finset.mem_univ i) h
          _ = if i = j then 1 else 0 := by rw [mul_zero, sub_zero, hfix j hlt i]
      · rw [hjk]
        have hvk : 2 * v i * ∑ m : Fin 4, v m * O m k = w i := by
          have hdot : ∑ m : Fin 4, v m * O m k = (1 - O k k) / nrm := by
            calc ∑ m : Fin 4, v m * O m k
                = (∑ m : Fin 4, w m * O m k) / nrm := by
                    simp only [v, div_mul_eq_mul_div, ← Finset.sum_div]
              _ = (1 - O k k) / nrm := by rw [hw_dot_Ok]
          rw [hdot]
          dsimp only [v]
          have h2 : 2 * (1 - O k k) = nrm ^ 2 := by rw [hnrm_sq, hw_sq_eq]
          have hne' : nrm ≠ 0 := hnrm_pos.ne'
          field_simp [hne']
          rw [← h2]; ring
        calc ∑ m : Fin 4, ((if i = m then (1 : ℝ) else 0) - 2 * v i * v m) * O m k
            = ∑ m : Fin 4, (if i = m then (1 : ℝ) else 0) * O m k -
              2 * v i * ∑ m : Fin 4, v m * O m k := by
                simp only [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
          _ = O i k - w i := by
                rw [hvk]
                congr 1
                rw [Finset.sum_eq_single i]
                · simp
                · intro m _ hm; simp [Ne.symm hm]
                · intro h; exact absurd (Finset.mem_univ i) h
          _ = if i = k then 1 else 0 := by simp [w]

private lemma so4_eq_even_householders (O : Matrix (Fin 4) (Fin 4) ℝ)
    (hO : Oᵀ * O = 1) (hdet : O.det = 1) :
    ∃ L : List (Fin 4 → ℝ), Even L.length ∧ (∀ v ∈ L, ∑ i : Fin 4, v i ^ 2 = 1) ∧
      O = (L.map householder).prod := by
  obtain ⟨L0, hL0u, hP0o, hP0f⟩ := householder_step 0 O hO (fun j hj => by omega)
  let P0 := (L0.map householder).prod * O
  obtain ⟨L1, hL1u, hP1o, hP1f⟩ := householder_step 1 P0 hP0o (fun j hj => hP0f j (by omega))
  let P1 := (L1.map householder).prod * P0
  obtain ⟨L2, hL2u, hP2o, hP2f⟩ := householder_step 2 P1 hP1o (fun j hj => hP1f j (by omega))
  let P2 := (L2.map householder).prod * P1
  obtain ⟨L3, hL3u, _, hP3f⟩ := householder_step 3 P2 hP2o (fun j hj => hP2f j (by omega))
  let Lall : List (Fin 4 → ℝ) := L3 ++ L2 ++ L1 ++ L0
  have hLall_u : ∀ v ∈ Lall, ∑ i : Fin 4, v i ^ 2 = 1 := by
    intro v hv
    simp only [Lall, List.mem_append] at hv
    rcases hv with (((h | h) | h) | h)
    · exact hL3u v h
    · exact hL2u v h
    · exact hL1u v h
    · exact hL0u v h
  have hprod_eq_one : (Lall.map householder).prod * O = 1 := by
    have hP3 : (Lall.map householder).prod * O = (L3.map householder).prod * P2 := by
      simp only [Lall, P2, P1, P0, List.map_append, List.prod_append, Matrix.mul_assoc]
    rw [hP3]
    ext i j
    exact hP3f j (by omega) i
  have hinv : ∀ (L : List (Fin 4 → ℝ)), (∀ v ∈ L, ∑ i : Fin 4, v i ^ 2 = 1) →
      (L.reverse.map householder).prod * (L.map householder).prod = 1 := by
    intro L hL
    induction L with
    | nil => simp
    | cons v vs ih =>
        have hv : ∑ i : Fin 4, v i ^ 2 = 1 := hL v (by simp)
        have hvs : ∀ u ∈ vs, ∑ i : Fin 4, u i ^ 2 = 1 := fun u hu => hL u (by simp [hu])
        simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
          List.prod_append, List.prod_cons, List.prod_nil, mul_one]
        rw [Matrix.mul_assoc, ← Matrix.mul_assoc (householder v), householder_mul_self hv,
          Matrix.one_mul]
        exact ih hvs
  have hO_eq : O = (Lall.reverse.map householder).prod := by
    calc O = 1 * O := (Matrix.one_mul O).symm
      _ = ((Lall.reverse.map householder).prod * (Lall.map householder).prod) * O := by
            rw [hinv Lall hLall_u]
      _ = (Lall.reverse.map householder).prod * ((Lall.map householder).prod * O) := by
            rw [Matrix.mul_assoc]
      _ = (Lall.reverse.map householder).prod := by rw [hprod_eq_one, Matrix.mul_one]
  have hdet_prod : ∀ (L : List (Fin 4 → ℝ)), (∀ v ∈ L, ∑ i : Fin 4, v i ^ 2 = 1) →
      ((L.map householder).prod).det = (-1 : ℝ) ^ L.length := by
    intro L hL
    induction L with
    | nil => simp
    | cons v vs ih =>
        simp only [List.map_cons, List.prod_cons, Matrix.det_mul,
          householder_det (hL v (by simp)), ih (fun u hu => hL u (by simp [hu])),
          List.length_cons, pow_succ']
  have hLrev_u : ∀ v ∈ Lall.reverse, ∑ i : Fin 4, v i ^ 2 = 1 := fun v hv =>
    hLall_u v (List.mem_reverse.mp hv)
  have hpow : (-1 : ℝ) ^ Lall.reverse.length = 1 := by
    rw [← hdet_prod Lall.reverse hLrev_u, ← hO_eq, hdet]
  have heven : Even Lall.reverse.length := by
    rcases Nat.even_or_odd Lall.reverse.length with h | ⟨m, hm⟩
    · exact h
    · rw [hm, pow_add, pow_mul] at hpow
      norm_num at hpow
  exact ⟨Lall.reverse, heven, hLrev_u, hO_eq⟩

private lemma so4_eq_magicM_kron (O : Matrix (Fin 4) (Fin 4) ℝ)
    (hO : Oᵀ * O = 1) (hdet : O.det = 1) :
    ∃ a ∈ Matrix.unitaryGroup Bool ℂ, ∃ b ∈ Matrix.unitaryGroup Bool ℂ,
      O.map Complex.ofReal = magicMᴴ * (a ⊗ₖ b) * magicM := by
  obtain ⟨L, heven, hLu, hO_eq⟩ := so4_eq_even_householders O hO hdet
  have hpair : ∀ (M : List (Fin 4 → ℝ)), Even M.length →
      (∀ v ∈ M, ∑ i : Fin 4, v i ^ 2 = 1) →
      ∃ A ∈ Matrix.unitaryGroup Bool ℂ, ∃ B ∈ Matrix.unitaryGroup Bool ℂ,
        ∀ x : Fin 4 → ℝ, matOfVec (((M.map householder).prod).mulVec x) = A * matOfVec x * B := by
    intro M
    induction M using List.twoStepInduction with
    | nil =>
        intro _ _
        exact ⟨1, Submonoid.one_mem _, 1, Submonoid.one_mem _, fun x => by simp⟩
    | singleton v =>
        intro hev _
        simp only [List.length_singleton] at hev
        rcases hev with ⟨m, hm⟩
        omega
    | cons_cons u v rest ih =>
        intro hev hMu
        have hu : ∑ i : Fin 4, u i ^ 2 = 1 := hMu u (by simp)
        have hv : ∑ i : Fin 4, v i ^ 2 = 1 := hMu v (by simp)
        have hrest_u : ∀ w ∈ rest, ∑ i : Fin 4, w i ^ 2 = 1 := fun w hw => hMu w (by simp [hw])
        have hrest_ev : Even rest.length := by
          simp only [List.length_cons] at hev
          rcases hev with ⟨m, hm⟩
          exact ⟨m - 1, by omega⟩
        obtain ⟨A', hA', B', hB', hrest⟩ := ih hrest_ev hrest_u
        let U : Matrix Bool Bool ℂ := matOfVec u
        let V : Matrix Bool Bool ℂ := matOfVec v
        have hU : U ∈ Matrix.unitaryGroup Bool ℂ := matOfVec_unitary hu
        have hV : V ∈ Matrix.unitaryGroup Bool ℂ := matOfVec_unitary hv
        have hVstar : Vᴴ ∈ Matrix.unitaryGroup Bool ℂ := Unitary.star_mem hV
        refine ⟨U * Vᴴ * A', Submonoid.mul_mem _ (Submonoid.mul_mem _ hU hVstar) hA',
          B' * (Vᴴ * U), Submonoid.mul_mem _ hB' (Submonoid.mul_mem _ hVstar hU), fun x => ?_⟩
        simp only [List.map_cons, List.prod_cons, Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
        rw [matOfVec_householder hu, matOfVec_householder hv, hrest]
        simp only [Matrix.conjTranspose_neg, Matrix.conjTranspose_mul,
          Matrix.conjTranspose_conjTranspose, Matrix.mul_neg, Matrix.neg_mul, neg_neg,
          Matrix.mul_assoc, U, V]
  obtain ⟨A, hA, B, hB, hAB⟩ := hpair L heven hLu
  have hBt : Bᵀ ∈ Matrix.unitaryGroup Bool ℂ := by
    rw [Matrix.mem_unitaryGroup_iff']
    have hB' : B * Bᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hB
    have htr := congrArg Matrix.transpose hB'
    rw [Matrix.transpose_mul, Matrix.transpose_one] at htr
    have hct : (Bᵀ)ᴴ = Bᴴᵀ := by ext i j; simp [Matrix.conjTranspose_apply]
    rw [Matrix.star_eq_conjTranspose, hct]
    exact htr
  refine ⟨A, hA, Bᵀ, hBt, ?_⟩
  have hMO : magicM * O.map Complex.ofReal = (A ⊗ₖ Bᵀ) * magicM := by
    ext ⟨a, b⟩ j
    let e_j : Fin 4 → ℝ := fun i => if i = j then 1 else 0
    have hcol : ∀ k, (O.mulVec e_j) k = O k j := by
      intro k
      simp only [Matrix.mulVec, dotProduct, e_j]
      rw [Finset.sum_eq_single j]
      · simp
      · intro m _ hm; simp [hm]
      · intro h; exact absurd (Finset.mem_univ j) h
    have h1 := hAB e_j
    rw [← hO_eq] at h1
    have h1ab := congrFun (congrFun h1 a) b
    rw [matOfVec_eq_magicM] at h1ab
    have hLHS : (magicM.mulVec (fun k => ((O.mulVec e_j) k : ℂ))) (a, b) =
        (magicM * O.map Complex.ofReal) (a, b) j := by
      simp_rw [hcol]
      simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.map_apply]
    have hRHS : (A * matOfVec e_j * B) a b =
        ((Real.sqrt 2 : ℝ) : ℂ) * ((A ⊗ₖ Bᵀ) * magicM) (a, b) j := by
      simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.transpose_apply,
        Fintype.sum_prod_type]
      have hmv : ∀ c d, matOfVec e_j c d = ((Real.sqrt 2 : ℝ) : ℂ) * magicM (c, d) j := by
        intro c d
        rw [matOfVec_eq_magicM]
        congr 1
        simp only [Matrix.mulVec, dotProduct, e_j]
        rw [Finset.sum_eq_single j]
        · simp
        · intro m _ hm; simp [hm]
        · intro h; exact absurd (Finset.mem_univ j) h
      simp_rw [hmv, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
      ring
    rw [hLHS, hRHS] at h1ab
    exact mul_left_cancel₀ sqrt2_ne_zero_complex h1ab
  calc O.map Complex.ofReal = 1 * O.map Complex.ofReal := (Matrix.one_mul _).symm
    _ = (magicMᴴ * magicM) * O.map Complex.ofReal := by rw [magicM_conjTranspose_mul]
    _ = magicMᴴ * (magicM * O.map Complex.ofReal) := by rw [Matrix.mul_assoc]
    _ = magicMᴴ * ((A ⊗ₖ Bᵀ) * magicM) := by rw [hMO]
    _ = magicMᴴ * (A ⊗ₖ Bᵀ) * magicM := by rw [Matrix.mul_assoc]

/-! ### Part 2: Vatan–Williams 3-CNOT realization of canonical operators -/

private def cnotRev : Matrix (Bool × Bool) (Bool × Bool) ℂ :=
  cnot.submatrix Prod.swap Prod.swap

private def matIY : Matrix Bool Bool ℂ :=
  Matrix.of fun a b => match a, b with
    | false, true => 1
    | true, false => -1
    | _, _ => 0

private lemma ry_eq_add_matIY (θ : ℝ) :
    ry θ = ((Real.cos (θ / 2) : ℝ) : ℂ) • (1 : Matrix Bool Bool ℂ) +
      ((Real.sin (θ / 2) : ℝ) : ℂ) • matIY := by
  ext a b; cases a <;> cases b <;> simp [ry, matIY]

private lemma rz_eq_sub_pauliZ (θ : ℝ) :
    rz θ = ((Real.cos (θ / 2) : ℝ) : ℂ) • (1 : Matrix Bool Bool ℂ) -
      (((Real.sin (θ / 2) : ℝ) : ℂ) * Complex.I) • pauliZ := by
  ext a b
  cases a <;> cases b <;>
    simp only [rz, pauliZ, Matrix.diagonal_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.one_apply, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, mul_zero, mul_one,
      sub_zero]
  · rw [show -((θ : ℂ) / 2) * Complex.I = ((-(θ / 2) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    push_cast; ring
  · rw [show (θ : ℂ) / 2 * Complex.I = ((θ / 2 : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    ring

private def dSW_diag : Fin 4 → ℂ := fun i => if i.val = 2 then -1 else 1
private def dXX_diag : Fin 4 → ℂ := fun i => match i.val with | 0 => 1 | 1 => 1 | _ => -1
private def dYY_diag : Fin 4 → ℂ := fun i => match i.val with | 0 => -1 | 1 => 1 | 2 => -1 | _ => 1
private def dZZ_diag : Fin 4 → ℂ := fun i => match i.val with | 0 => 1 | 1 => -1 | 2 => -1 | _ => 1

private lemma magicM_conj_SW : magicMᴴ * swapGate * magicM = Matrix.diagonal dSW_diag := by
  have hmul : swapGate * magicM = magicM * Matrix.diagonal dSW_diag := by
    ext ⟨p, q⟩ j
    cases p <;> cases q <;> fin_cases j <;>
      (simp [magicM, swapGate, dSW_diag, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_four];
       try ring)
  rw [Matrix.mul_assoc, hmul, ← Matrix.mul_assoc, magicM_conjTranspose_mul, Matrix.one_mul]

private lemma magicM_conj_XX :
    magicMᴴ * (pauliX ⊗ₖ pauliX) * magicM = Matrix.diagonal dXX_diag := by
  have hmul : (pauliX ⊗ₖ pauliX) * magicM = magicM * Matrix.diagonal dXX_diag := by
    ext ⟨p, q⟩ j
    cases p <;> cases q <;> fin_cases j <;>
      (simp [magicM, pauliX, dXX_diag, Matrix.mul_apply, Matrix.kroneckerMap_apply,
        Fintype.sum_prod_type, Fin.sum_univ_four]; try ring)
  rw [Matrix.mul_assoc, hmul, ← Matrix.mul_assoc, magicM_conjTranspose_mul, Matrix.one_mul]

private lemma magicM_conj_YY :
    magicMᴴ * (pauliY ⊗ₖ pauliY) * magicM = Matrix.diagonal dYY_diag := by
  have hmul : (pauliY ⊗ₖ pauliY) * magicM = magicM * Matrix.diagonal dYY_diag := by
    ext ⟨p, q⟩ j
    cases p <;> cases q <;> fin_cases j <;>
      (simp [magicM, pauliY, dYY_diag, Matrix.mul_apply, Matrix.kroneckerMap_apply,
        Fintype.sum_prod_type, Fin.sum_univ_four]; try ring)
  rw [Matrix.mul_assoc, hmul, ← Matrix.mul_assoc, magicM_conjTranspose_mul, Matrix.one_mul]

private lemma magicM_conj_ZZ :
    magicMᴴ * (pauliZ ⊗ₖ pauliZ) * magicM = Matrix.diagonal dZZ_diag := by
  have hmul : (pauliZ ⊗ₖ pauliZ) * magicM = magicM * Matrix.diagonal dZZ_diag := by
    ext ⟨p, q⟩ j
    cases p <;> cases q <;> fin_cases j <;>
      (simp [magicM, pauliZ, dZZ_diag, Matrix.mul_apply, Matrix.kroneckerMap_apply,
        Fintype.sum_prod_type, Fin.sum_univ_four]; try ring)
  rw [Matrix.mul_assoc, hmul, ← Matrix.mul_assoc, magicM_conjTranspose_mul, Matrix.one_mul]

private lemma vatan_williams_diag (a b c : ℝ) :
    magicMᴴ *
      (((1 : Matrix Bool Bool ℂ) ⊗ₖ phaseS) * cnotRev * (rz a ⊗ₖ ry c) * cnot *
        ((1 : Matrix Bool Bool ℂ) ⊗ₖ ry b) * cnotRev * (phaseSᴴ ⊗ₖ (1 : Matrix Bool Bool ℂ))) *
      magicM =
    Matrix.diagonal (fun i : Fin 4 =>
      match i.val with
      | 0 => Complex.exp (((-(c / 2) - b / 2 - a / 2) : ℝ) * Complex.I)
      | 1 => Complex.exp (((-(c / 2) + b / 2 + a / 2) : ℝ) * Complex.I)
      | 2 => -Complex.exp (((c / 2 - b / 2 + a / 2) : ℝ) * Complex.I)
      | _ => Complex.exp (((c / 2 + b / 2 - a / 2) : ℝ) * Complex.I)) := by
  have h2i := sqrt2_inv_sq_complex
  have hcnotRev_sq : cnotRev * cnotRev = 1 := by
    ext ⟨p, q⟩ ⟨r, s⟩
    cases p <;> cases q <;> cases r <;> cases s <;>
      simp [cnotRev, cnot, Matrix.mul_apply, Fintype.sum_prod_type]
  have hBAB : cnotRev * cnot * cnotRev = swapGate := by
    ext ⟨p, q⟩ ⟨r, s⟩
    cases p <;> cases q <;> cases r <;> cases s <;>
      simp [cnotRev, cnot, swapGate, Matrix.mul_apply, Fintype.sum_prod_type]
  have hB_Z1 : cnotRev * (pauliZ ⊗ₖ (1 : Matrix Bool Bool ℂ)) * cnotRev = pauliZ ⊗ₖ pauliZ := by
    ext ⟨p, q⟩ ⟨r, s⟩
    cases p <;> cases q <;> cases r <;> cases s <;>
      simp [cnotRev, cnot, pauliZ, Matrix.mul_apply, Matrix.kroneckerMap_apply, Fintype.sum_prod_type]
  have hB_1Y : cnotRev * ((1 : Matrix Bool Bool ℂ) ⊗ₖ matIY) * cnotRev = pauliX ⊗ₖ matIY := by
    ext ⟨p, q⟩ ⟨r, s⟩
    cases p <;> cases q <;> cases r <;> cases s <;>
      simp [cnotRev, cnot, matIY, pauliX, Matrix.mul_apply, Matrix.kroneckerMap_apply, Fintype.sum_prod_type]
  have hZZ_swap : (pauliZ ⊗ₖ pauliZ) * swapGate = swapGate * (pauliZ ⊗ₖ pauliZ) := by
    ext ⟨p, q⟩ ⟨r, s⟩
    cases p <;> cases q <;> cases r <;> cases s <;>
      simp [swapGate, pauliZ, Matrix.mul_apply, Matrix.kroneckerMap_apply, Fintype.sum_prod_type]
  have hXY_swap : (pauliX ⊗ₖ matIY) * swapGate = swapGate * (matIY ⊗ₖ pauliX) := by
    ext ⟨p, q⟩ ⟨r, s⟩
    cases p <;> cases q <;> cases r <;> cases s <;>
      simp [swapGate, pauliX, matIY, Matrix.mul_apply, Matrix.kroneckerMap_apply, Fintype.sum_prod_type]
  have h1S_swap : ((1 : Matrix Bool Bool ℂ) ⊗ₖ phaseS) * swapGate =
      swapGate * (phaseS ⊗ₖ (1 : Matrix Bool Bool ℂ)) := by
    ext ⟨p, q⟩ ⟨r, s⟩
    cases p <;> cases q <;> cases r <;> cases s <;>
      simp [swapGate, phaseS, Matrix.mul_apply, Matrix.kroneckerMap_apply, Fintype.sum_prod_type]
  have hS_Sh : phaseS * phaseSᴴ = 1 := by
    ext p q; cases p <;> cases q <;> simp [phaseS, Matrix.mul_apply]
  have hSh_S : phaseSᴴ * phaseS = 1 := by
    ext p q; cases p <;> cases q <;> simp [phaseS, Matrix.mul_apply]
  have hS_ZZ : (phaseS ⊗ₖ (1 : Matrix Bool Bool ℂ)) * (pauliZ ⊗ₖ pauliZ) *
      (phaseSᴴ ⊗ₖ (1 : Matrix Bool Bool ℂ)) = pauliZ ⊗ₖ pauliZ := by
    have h1 : phaseS * pauliZ * phaseSᴴ = pauliZ := by
      ext p q; cases p <;> cases q <;> simp [phaseS, pauliZ, Matrix.mul_apply]
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, h1, Matrix.one_mul, Matrix.mul_one]
  have hS_YX : (phaseS ⊗ₖ (1 : Matrix Bool Bool ℂ)) * (matIY ⊗ₖ pauliX) *
      (phaseSᴴ ⊗ₖ (1 : Matrix Bool Bool ℂ)) = (-Complex.I) • (pauliX ⊗ₖ pauliX) := by
    have h1 : phaseS * matIY * phaseSᴴ = (-Complex.I) • pauliX := by
      ext p q; cases p <;> cases q <;> simp [phaseS, matIY, pauliX, Matrix.mul_apply]
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, h1, Matrix.one_mul, Matrix.mul_one,
      Matrix.smul_kronecker]
  have hS_XY : (phaseS ⊗ₖ (1 : Matrix Bool Bool ℂ)) * (pauliX ⊗ₖ matIY) *
      (phaseSᴴ ⊗ₖ (1 : Matrix Bool Bool ℂ)) = Complex.I • (pauliY ⊗ₖ pauliY) := by
    have h1 : phaseS * pauliX * phaseSᴴ = pauliY := by
      ext p q; cases p <;> cases q <;> simp [phaseS, pauliX, pauliY, Matrix.mul_apply]
    have hIY : matIY = Complex.I • pauliY := by
      ext p q; cases p <;> cases q <;> simp [matIY, pauliY]
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, h1, Matrix.one_mul, Matrix.mul_one,
      hIY, Matrix.kronecker_smul]
  have hB_rz : cnotRev * (rz a ⊗ₖ (1 : Matrix Bool Bool ℂ)) * cnotRev =
      ((Real.cos (a / 2) : ℝ) : ℂ) • (1 : Matrix (Bool × Bool) (Bool × Bool) ℂ) -
      (((Real.sin (a / 2) : ℝ) : ℂ) * Complex.I) • (pauliZ ⊗ₖ pauliZ) := by
    have hsub_k : ∀ A B C : Matrix Bool Bool ℂ, (A - B) ⊗ₖ C = A ⊗ₖ C - B ⊗ₖ C := fun A B C => by
      ext ⟨p, q⟩ ⟨r, s⟩; simp [Matrix.kroneckerMap_apply]; ring
    rw [rz_eq_sub_pauliZ, hsub_k, Matrix.smul_kronecker, Matrix.smul_kronecker,
      Matrix.one_kronecker_one, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hcnotRev_sq, hB_Z1]
  have hB_ry : ∀ θ : ℝ, cnotRev * ((1 : Matrix Bool Bool ℂ) ⊗ₖ ry θ) * cnotRev =
      ((Real.cos (θ / 2) : ℝ) : ℂ) • (1 : Matrix (Bool × Bool) (Bool × Bool) ℂ) +
      ((Real.sin (θ / 2) : ℝ) : ℂ) • (pauliX ⊗ₖ matIY) := fun θ => by
    rw [ry_eq_add_matIY, Matrix.kronecker_add, Matrix.kronecker_smul, Matrix.kronecker_smul,
      Matrix.one_kronecker_one, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hcnotRev_sq, hB_1Y]
  let E_a : Matrix (Bool × Bool) (Bool × Bool) ℂ :=
    ((Real.cos (a / 2) : ℝ) : ℂ) • 1 - (((Real.sin (a / 2) : ℝ) : ℂ) * Complex.I) • (pauliZ ⊗ₖ pauliZ)
  let E_c : Matrix (Bool × Bool) (Bool × Bool) ℂ :=
    ((Real.cos (c / 2) : ℝ) : ℂ) • 1 - (((Real.sin (c / 2) : ℝ) : ℂ) * Complex.I) • (pauliX ⊗ₖ pauliX)
  let E_b : Matrix (Bool × Bool) (Bool × Bool) ℂ :=
    ((Real.cos (b / 2) : ℝ) : ℂ) • 1 + (((Real.sin (b / 2) : ℝ) : ℂ) * Complex.I) • (pauliY ⊗ₖ pauliY)
  have hS_conj_prod : ∀ X Y : Matrix (Bool × Bool) (Bool × Bool) ℂ,
      (phaseS ⊗ₖ (1 : Matrix Bool Bool ℂ)) * (X * Y) * (phaseSᴴ ⊗ₖ (1 : Matrix Bool Bool ℂ)) =
      ((phaseS ⊗ₖ 1) * X * (phaseSᴴ ⊗ₖ 1)) * ((phaseS ⊗ₖ 1) * Y * (phaseSᴴ ⊗ₖ 1)) := by
    intro X Y
    have h1 : (phaseSᴴ ⊗ₖ (1 : Matrix Bool Bool ℂ)) * (phaseS ⊗ₖ (1 : Matrix Bool Bool ℂ)) = 1 := by
      rw [← Matrix.mul_kronecker_mul, hSh_S, Matrix.mul_one, Matrix.one_kronecker_one]
    calc (phaseS ⊗ₖ 1) * (X * Y) * (phaseSᴴ ⊗ₖ 1)
        = (phaseS ⊗ₖ 1) * (X * (1 * Y)) * (phaseSᴴ ⊗ₖ 1) := by rw [Matrix.one_mul]
      _ = (phaseS ⊗ₖ 1) * (X * (((phaseSᴴ ⊗ₖ 1) * (phaseS ⊗ₖ 1)) * Y)) * (phaseSᴴ ⊗ₖ 1) := by rw [h1]
      _ = _ := by simp only [Matrix.mul_assoc]
  have hS_1 : (phaseS ⊗ₖ (1 : Matrix Bool Bool ℂ)) * (1 : Matrix (Bool × Bool) (Bool × Bool) ℂ) *
      (phaseSᴴ ⊗ₖ (1 : Matrix Bool Bool ℂ)) = 1 := by
    rw [Matrix.mul_one, ← Matrix.mul_kronecker_mul, hS_Sh, Matrix.mul_one, Matrix.one_kronecker_one]
  have hfactor :
      ((1 : Matrix Bool Bool ℂ) ⊗ₖ phaseS) * cnotRev * (rz a ⊗ₖ ry c) * cnot *
        ((1 : Matrix Bool Bool ℂ) ⊗ₖ ry b) * cnotRev * (phaseSᴴ ⊗ₖ (1 : Matrix Bool Bool ℂ)) =
      swapGate * (E_a * E_c * E_b) := by
    have hrzry : rz a ⊗ₖ ry c = (rz a ⊗ₖ 1) * (1 ⊗ₖ ry c) := by
      rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
    have hmid :
        cnotRev * (rz a ⊗ₖ ry c) * cnot * ((1 : Matrix Bool Bool ℂ) ⊗ₖ ry b) * cnotRev =
        (cnotRev * (rz a ⊗ₖ 1) * cnotRev) *
        (cnotRev * (1 ⊗ₖ ry c) * cnotRev) *
        (cnotRev * cnot * cnotRev) *
        (cnotRev * (1 ⊗ₖ ry b) * cnotRev) := by
      calc cnotRev * (rz a ⊗ₖ ry c) * cnot * (1 ⊗ₖ ry b) * cnotRev
          = cnotRev * (rz a ⊗ₖ 1) * (cnotRev * cnotRev) * (1 ⊗ₖ ry c) * (cnotRev * cnotRev) *
            cnot * (cnotRev * cnotRev) * (1 ⊗ₖ ry b) * cnotRev := by
              rw [hrzry, hcnotRev_sq]; simp only [Matrix.mul_one, Matrix.mul_assoc]
        _ = _ := by simp only [Matrix.mul_assoc]
    have hpush1 : E_a * swapGate = swapGate * E_a := by
      simp only [E_a, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.one_mul, Matrix.mul_one, hZZ_swap]
    have hpush2 :
        (((Real.cos (c / 2) : ℝ) : ℂ) • (1 : Matrix (Bool × Bool) (Bool × Bool) ℂ) +
          ((Real.sin (c / 2) : ℝ) : ℂ) • (pauliX ⊗ₖ matIY)) * swapGate =
        swapGate * (((Real.cos (c / 2) : ℝ) : ℂ) • 1 +
          ((Real.sin (c / 2) : ℝ) : ℂ) • (matIY ⊗ₖ pauliX)) := by
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.one_mul, Matrix.mul_one, hXY_swap]
    have hSEa : (phaseS ⊗ₖ (1 : Matrix Bool Bool ℂ)) * E_a * (phaseSᴴ ⊗ₖ 1) = E_a := by
      simp only [E_a, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, hS_1, hS_ZZ]
    have hSEc : (phaseS ⊗ₖ (1 : Matrix Bool Bool ℂ)) *
        (((Real.cos (c / 2) : ℝ) : ℂ) • 1 + ((Real.sin (c / 2) : ℝ) : ℂ) • (matIY ⊗ₖ pauliX)) *
        (phaseSᴴ ⊗ₖ 1) = E_c := by
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_smul, Matrix.smul_mul, hS_1, hS_YX]
      ext p q; simp [E_c]; ring
    have hSEb : (phaseS ⊗ₖ (1 : Matrix Bool Bool ℂ)) *
        (((Real.cos (b / 2) : ℝ) : ℂ) • 1 + ((Real.sin (b / 2) : ℝ) : ℂ) • (pauliX ⊗ₖ matIY)) *
        (phaseSᴴ ⊗ₖ 1) = E_b := by
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, hS_1, hS_XY,
        smul_smul, E_b]
    calc ((1 : Matrix Bool Bool ℂ) ⊗ₖ phaseS) * cnotRev * (rz a ⊗ₖ ry c) * cnot *
          ((1 : Matrix Bool Bool ℂ) ⊗ₖ ry b) * cnotRev * (phaseSᴴ ⊗ₖ (1 : Matrix Bool Bool ℂ))
        = (1 ⊗ₖ phaseS) * (cnotRev * (rz a ⊗ₖ ry c) * cnot * (1 ⊗ₖ ry b) * cnotRev) *
          (phaseSᴴ ⊗ₖ 1) := by simp only [Matrix.mul_assoc]
      _ = (1 ⊗ₖ phaseS) * (E_a *
            (((Real.cos (c / 2) : ℝ) : ℂ) • 1 + ((Real.sin (c / 2) : ℝ) : ℂ) • (pauliX ⊗ₖ matIY)) *
            swapGate *
            (((Real.cos (b / 2) : ℝ) : ℂ) • 1 + ((Real.sin (b / 2) : ℝ) : ℂ) • (pauliX ⊗ₖ matIY))) *
          (phaseSᴴ ⊗ₖ 1) := by rw [hmid, hB_rz, hB_ry c, hBAB, hB_ry b]
      _ = ((1 ⊗ₖ phaseS) * swapGate) *
          (E_a * (((Real.cos (c / 2) : ℝ) : ℂ) • 1 + ((Real.sin (c / 2) : ℝ) : ℂ) • (matIY ⊗ₖ pauliX)) *
            (((Real.cos (b / 2) : ℝ) : ℂ) • 1 + ((Real.sin (b / 2) : ℝ) : ℂ) • (pauliX ⊗ₖ matIY))) *
          (phaseSᴴ ⊗ₖ 1) := by
            have hsw : E_a * (((Real.cos (c / 2) : ℝ) : ℂ) • 1 +
                ((Real.sin (c / 2) : ℝ) : ℂ) • (pauliX ⊗ₖ matIY)) * swapGate =
                swapGate * (E_a * (((Real.cos (c / 2) : ℝ) : ℂ) • 1 +
                ((Real.sin (c / 2) : ℝ) : ℂ) • (matIY ⊗ₖ pauliX))) := by
              rw [Matrix.mul_assoc E_a, hpush2, ← Matrix.mul_assoc, hpush1, Matrix.mul_assoc]
            rw [hsw]; simp only [Matrix.mul_assoc]
      _ = swapGate * ((phaseS ⊗ₖ 1) *
          (E_a * (((Real.cos (c / 2) : ℝ) : ℂ) • 1 + ((Real.sin (c / 2) : ℝ) : ℂ) • (matIY ⊗ₖ pauliX)) *
            (((Real.cos (b / 2) : ℝ) : ℂ) • 1 + ((Real.sin (b / 2) : ℝ) : ℂ) • (pauliX ⊗ₖ matIY))) *
          (phaseSᴴ ⊗ₖ 1)) := by rw [h1S_swap]; simp only [Matrix.mul_assoc]
      _ = swapGate * (E_a * E_c * E_b) := by
            rw [hS_conj_prod, hS_conj_prod, hSEa, hSEc, hSEb]
  rw [hfactor]
  -- Conjugate each of `swapGate, E_a, E_c, E_b` into diagonal form via `magicM`.
  let dSW : Fin 4 → ℂ := dSW_diag
  let dXX : Fin 4 → ℂ := dXX_diag
  let dYY : Fin 4 → ℂ := dYY_diag
  let dZZ : Fin 4 → ℂ := dZZ_diag
  have hSW : magicMᴴ * swapGate * magicM = Matrix.diagonal dSW := magicM_conj_SW
  have hXX : magicMᴴ * (pauliX ⊗ₖ pauliX) * magicM = Matrix.diagonal dXX := magicM_conj_XX
  have hYY : magicMᴴ * (pauliY ⊗ₖ pauliY) * magicM = Matrix.diagonal dYY := magicM_conj_YY
  have hZZ : magicMᴴ * (pauliZ ⊗ₖ pauliZ) * magicM = Matrix.diagonal dZZ := magicM_conj_ZZ
  have hM_prod : ∀ X Y : Matrix (Bool × Bool) (Bool × Bool) ℂ,
      magicMᴴ * (X * Y) * magicM = (magicMᴴ * X * magicM) * (magicMᴴ * Y * magicM) := by
    intro X Y
    calc magicMᴴ * (X * Y) * magicM
        = magicMᴴ * (X * ((magicM * magicMᴴ) * Y)) * magicM := by
            rw [magicM_mul_conjTranspose, Matrix.one_mul]
      _ = _ := by simp only [Matrix.mul_assoc]
  have hEa_diag : magicMᴴ * E_a * magicM =
      Matrix.diagonal (fun i => ((Real.cos (a / 2) : ℝ) : ℂ) -
        ((Real.sin (a / 2) : ℝ) : ℂ) * Complex.I * dZZ i) := by
    simp only [E_a, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, magicM_conjTranspose_mul, hZZ]
    ext i j; by_cases hij : i = j <;> simp [hij]
  have hEc_diag : magicMᴴ * E_c * magicM =
      Matrix.diagonal (fun i => ((Real.cos (c / 2) : ℝ) : ℂ) -
        ((Real.sin (c / 2) : ℝ) : ℂ) * Complex.I * dXX i) := by
    simp only [E_c, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, magicM_conjTranspose_mul, hXX]
    ext i j; by_cases hij : i = j <;> simp [hij]
  have hEb_diag : magicMᴴ * E_b * magicM =
      Matrix.diagonal (fun i => ((Real.cos (b / 2) : ℝ) : ℂ) +
        ((Real.sin (b / 2) : ℝ) : ℂ) * Complex.I * dYY i) := by
    simp only [E_b, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, magicM_conjTranspose_mul, hYY]
    ext i j; by_cases hij : i = j <;> simp [hij]
  rw [hM_prod, hM_prod, hM_prod, hSW, hEa_diag, hEc_diag, hEb_diag,
    Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  have hexp_pos : ∀ x : ℝ, ((Real.cos x : ℝ) : ℂ) + ((Real.sin x : ℝ) : ℂ) * Complex.I =
      Complex.exp ((x : ℂ) * Complex.I) := fun x => by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hexp_neg : ∀ x : ℝ, ((Real.cos x : ℝ) : ℂ) - ((Real.sin x : ℝ) : ℂ) * Complex.I =
      Complex.exp ((-(x : ℝ) : ℂ) * Complex.I) := fun x => by
    rw [Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    ring
  fin_cases i
  · dsimp only [dSW, dZZ, dXX, dYY, dSW_diag, dZZ_diag, dXX_diag, dYY_diag]
    simp only [Fin.val_zero, OfNat.zero_ne_ofNat, ↓reduceIte, one_mul, mul_one, mul_neg,
      ← sub_eq_add_neg]
    rw [hexp_neg (a / 2), hexp_neg (c / 2), hexp_neg (b / 2), ← Complex.exp_add, ← Complex.exp_add]
    congr 1; push_cast; ring
  · dsimp only [dSW, dZZ, dXX, dYY, dSW_diag, dZZ_diag, dXX_diag, dYY_diag]
    simp only [Fin.val_one, OfNat.one_ne_ofNat, ↓reduceIte, one_mul, mul_one, mul_neg, sub_neg_eq_add]
    rw [hexp_pos (a / 2), hexp_neg (c / 2), hexp_pos (b / 2), ← Complex.exp_add, ← Complex.exp_add]
    congr 1; push_cast; ring
  · dsimp only [dSW, dZZ, dXX, dYY, dSW_diag, dZZ_diag, dXX_diag, dYY_diag]
    simp only [Fin.val_two, ↓reduceIte, neg_mul, one_mul, mul_one, mul_neg, sub_neg_eq_add,
      ← sub_eq_add_neg]
    rw [hexp_pos (a / 2), hexp_pos (c / 2), hexp_neg (b / 2), ← Complex.exp_add, ← Complex.exp_add]
    congr 2; push_cast; ring
  · dsimp only [dSW, dZZ, dXX, dYY, dSW_diag, dZZ_diag, dXX_diag, dYY_diag]
    have h3 : ((3 : Fin 4).val) = 3 := rfl
    simp only [h3, show (3 : ℕ) ≠ 2 by decide, ↓reduceIte, one_mul, mul_one, mul_neg, sub_neg_eq_add]
    rw [hexp_neg (a / 2), hexp_pos (c / 2), hexp_pos (b / 2), ← Complex.exp_add, ← Complex.exp_add]
    congr 1; push_cast; ring

/-! ### Part 3: Circuit helpers on 2 qubits -/

private def qubits2Equiv : Qubits 2 ≃ Bool × Bool where
  toFun y := (y 0, y 1)
  invFun p := ![p.1, p.2]
  left_inv y := by funext i; fin_cases i <;> rfl
  right_inv p := by rcases p with ⟨a, b⟩; rfl

private lemma submatrix_mul_equiv {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (A B : Matrix β β ℂ) :
    (A * B).submatrix e e = A.submatrix e e * B.submatrix e e := by
  ext y z
  simp only [Matrix.submatrix_apply, Matrix.mul_apply]
  exact (Fintype.sum_equiv e _ _ (fun _ => rfl)).symm

private lemma submatrix_mem_unitaryGroup {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (e : β ≃ α)
    {U : Matrix α α ℂ} (hU : U ∈ Matrix.unitaryGroup α ℂ) :
    U.submatrix e e ∈ Matrix.unitaryGroup β ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  have hU' : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  have hconj : (U.submatrix e e)ᴴ = Uᴴ.submatrix e e := by
    ext i j; simp [Matrix.conjTranspose_apply]
  rw [Matrix.star_eq_conjTranspose, hconj, ← submatrix_mul_equiv, hU']
  ext i j
  simp [Matrix.one_apply, e.injective.eq_iff]

private def singleWire (w : Fin 2) : Fin 1 ↪ Fin 2 :=
  ⟨fun _ => w, fun i j _ => Subsingleton.elim i j⟩

private def revWires : Fin 2 ↪ Fin 2 :=
  ⟨fun i => if i = 0 then 1 else 0, by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all⟩

private lemma ofMatrix1_mem_gateLib {M : Matrix Bool Bool ℂ}
    (hM : M ∈ Matrix.unitaryGroup Bool ℂ) :
    Gate.ofMatrix1 M ∈ gateLib := by
  left
  refine ⟨rfl, ?_⟩
  unfold Gate.IsUnitary Gate.ofMatrix1
  dsimp only
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  have hM' : Mᴴ * M = 1 := Matrix.mem_unitaryGroup_iff'.mp hM
  ext y z
  have h0 := congrFun (congrFun hM' (y 0)) (z 0)
  have heq : (y = z) ↔ (y 0 = z 0) := by
    constructor
    · intro h; rw [h]
    · intro h; funext i; rw [Fin.eq_zero i]; exact h
  rw [Matrix.mul_apply] at h0 ⊢
  have hsum :
      ∑ x : Qubits 1,
        (M.submatrix (fun b : Qubits 1 => b 0) (fun b => b 0))ᴴ y x *
        (M.submatrix (fun b : Qubits 1 => b 0) (fun b => b 0)) x z =
      ∑ b : Bool, Mᴴ (y 0) b * M b (z 0) := by
    refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) Bool) _ _ fun x => ?_
    simp [Matrix.conjTranspose_apply]
  rw [hsum, h0]
  simp [Matrix.one_apply, heq]

private noncomputable def oneQApp (M : Matrix Bool Bool ℂ)
    (hM : M ∈ Matrix.unitaryGroup Bool ℂ) (w : Fin 2) : GateApp gateLib 2 :=
  ⟨Gate.ofMatrix1 M, ofMatrix1_mem_gateLib hM, singleWire w⟩

private lemma embed_oneQ_0 (M : Matrix Bool Bool ℂ) :
    embedOp (Gate.ofMatrix1 M).mat (singleWire 0) =
      (M ⊗ₖ (1 : Matrix Bool Bool ℂ)).submatrix qubits2Equiv qubits2Equiv := by
  ext y z
  dsimp only [Gate.ofMatrix1, qubits2Equiv]
  simp only [embedOp, Matrix.submatrix_apply, Matrix.of_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Function.comp_apply, Equiv.coe_fn_mk]
  have hrange : ∀ a : Fin 2, a ∉ Set.range (singleWire 0) ↔ a = 1 := by
    intro a; fin_cases a
    · simp only [Set.mem_range, singleWire]
      exact ⟨fun h => absurd ⟨0, rfl⟩ h, fun h => by cases h⟩
    · simp only [Set.mem_range, not_exists, singleWire]
      exact ⟨fun _ => rfl, fun _ _ h => by cases h⟩
  have hsw : singleWire 0 0 = 0 := rfl
  simp only [hrange, forall_eq, hsw]
  by_cases h1 : y 1 = z 1 <;> simp [h1]

private lemma embed_oneQ_1 (M : Matrix Bool Bool ℂ) :
    embedOp (Gate.ofMatrix1 M).mat (singleWire 1) =
      ((1 : Matrix Bool Bool ℂ) ⊗ₖ M).submatrix qubits2Equiv qubits2Equiv := by
  ext y z
  dsimp only [Gate.ofMatrix1, qubits2Equiv]
  simp only [embedOp, Matrix.submatrix_apply, Matrix.of_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Function.comp_apply, Equiv.coe_fn_mk]
  have hrange : ∀ a : Fin 2, a ∉ Set.range (singleWire 1) ↔ a = 0 := by
    intro a; fin_cases a
    · simp only [Set.mem_range, not_exists, singleWire]
      exact ⟨fun _ => rfl, fun _ _ h => by cases h⟩
    · simp only [Set.mem_range, singleWire]
      exact ⟨fun h => absurd ⟨0, rfl⟩ h, fun h => by cases h⟩
  have hsw : singleWire 1 0 = 1 := rfl
  simp only [hrange, forall_eq, hsw]
  by_cases h0 : y 0 = z 0 <;> simp [h0]

private lemma embed_cnot_refl :
    embedOp cnotGate.mat (Function.Embedding.refl (Fin 2)) =
      cnot.submatrix qubits2Equiv qubits2Equiv := by
  ext y z
  dsimp only [cnotGate, Gate.ofMatrix2, qubits2Equiv]
  simp only [embedOp, Matrix.submatrix_apply, Matrix.of_apply, Equiv.coe_fn_mk]
  rw [if_pos (fun a ha => absurd ⟨a, rfl⟩ ha)]
  rfl

private lemma embed_cnot_rev :
    embedOp cnotGate.mat revWires =
      cnotRev.submatrix qubits2Equiv qubits2Equiv := by
  ext y z
  dsimp only [cnotGate, Gate.ofMatrix2, qubits2Equiv, cnotRev]
  simp only [embedOp, Matrix.submatrix_apply, Matrix.of_apply, Equiv.coe_fn_mk]
  have hsurj : ∀ a : Fin 2, a ∈ Set.range revWires := by
    intro a; fin_cases a
    · exact ⟨1, rfl⟩
    · exact ⟨0, rfl⟩
  rw [if_pos (fun a ha => absurd (hsurj a) ha)]
  rfl

private lemma ry_mem_unitaryGroup (α : ℝ) : ry α ∈ Matrix.unitaryGroup Bool ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  have hcs : ((Real.cos (α / 2) : ℝ) : ℂ) * ((Real.cos (α / 2) : ℝ) : ℂ) +
      ((Real.sin (α / 2) : ℝ) : ℂ) * ((Real.sin (α / 2) : ℝ) : ℂ) = 1 := by
    exact_mod_cast (by linarith [Real.cos_sq_add_sin_sq (α / 2)] :
      Real.cos (α / 2) * Real.cos (α / 2) + Real.sin (α / 2) * Real.sin (α / 2) = 1)
  ext a b
  cases a <;> cases b <;>
    simp only [ry, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Fintype.sum_bool,
      Matrix.one_apply, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false, Complex.star_def,
      Complex.ofReal_neg, map_neg, Complex.conj_ofReal, neg_mul, mul_neg, neg_neg]
  · rw [add_comm]; exact hcs
  · ring
  · ring
  · exact hcs

private lemma rz_mem_unitaryGroup (α : ℝ) : rz α ∈ Matrix.unitaryGroup Bool ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  ext a b
  cases a <;> cases b
  · simp only [rz, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply,
      Fintype.sum_bool, Matrix.one_apply, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false,
      mul_zero, zero_add, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add, Complex.conj_I,
      map_neg, map_mul, map_div₀, Complex.conj_ofReal, map_ofNat]
    have h0 : -((α : ℂ) / 2) * -Complex.I + -((α : ℂ) / 2) * Complex.I = 0 := by ring
    rw [h0, Complex.exp_zero]
  · simp [rz, Matrix.mul_apply]
  · simp [rz, Matrix.mul_apply]
  · simp only [rz, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply,
      Fintype.sum_bool, Matrix.one_apply, ↓reduceIte, Bool.false_eq_true, mul_zero,
      add_zero, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add, Complex.conj_I,
      map_mul, map_div₀, Complex.conj_ofReal, map_ofNat]
    have h0 : (α : ℂ) / 2 * -Complex.I + (α : ℂ) / 2 * Complex.I = 0 := by ring
    rw [h0, Complex.exp_zero]

private lemma phaseS_mem_unitaryGroup : phaseS ∈ Matrix.unitaryGroup Bool ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  ext a b; cases a <;> cases b <;> simp [phaseS, Matrix.mul_apply]

private lemma smul_mem_unitaryGroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    {z : ℂ} (hz : ‖z‖ = 1) {M : Matrix ι ι ℂ} (hM : M ∈ Matrix.unitaryGroup ι ℂ) :
    z • M ∈ Matrix.unitaryGroup ι ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  have hM' : Mᴴ * M = 1 := Matrix.mem_unitaryGroup_iff'.mp hM
  have hzz : star z * z = 1 := by
    rw [Complex.star_def, Complex.conj_mul', hz]; simp
  rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hzz, one_smul, hM']

private lemma upper_bound_two_qubit (U : Matrix (Qubits 2) (Qubits 2) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Qubits 2) ℂ) :
    ∃ c : Circuit gateLib 2, c.unitary = U ∧ cnotCount c ≤ 3 := by
  let U' : Matrix (Bool × Bool) (Bool × Bool) ℂ :=
    U.submatrix qubits2Equiv.symm qubits2Equiv.symm
  have hU' : U' ∈ Matrix.unitaryGroup (Bool × Bool) ℂ :=
    submatrix_mem_unitaryGroup qubits2Equiv.symm hU
  have hdet_norm : ‖U'.det‖ = 1 := det_mem_unitary_norm hU'
  have hdet_ne : U'.det ≠ 0 := by intro h; rw [h, norm_zero] at hdet_norm; norm_num at hdet_norm
  let φg : ℝ := Complex.arg U'.det / 4
  let ζ : ℂ := Complex.exp (-(φg : ℂ) * Complex.I)
  have hζ_norm : ‖ζ‖ = 1 := by
    dsimp only [ζ]; rw [← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I]
  have hζ_inv : star ζ * ζ = 1 := by
    rw [Complex.star_def, Complex.conj_mul', hζ_norm]; simp
  have hζ_pow4 : ζ ^ 4 = U'.det⁻¹ := by
    have harg : Complex.exp ((Complex.arg U'.det : ℂ) * Complex.I) = U'.det := by
      have h := Complex.norm_mul_exp_arg_mul_I U'.det
      rw [hdet_norm, Complex.ofReal_one, one_mul] at h
      exact h
    dsimp only [ζ]
    rw [← Complex.exp_nat_mul]
    have hexp : (4 : ℕ) * (-(φg : ℂ) * Complex.I) = -((Complex.arg U'.det : ℂ) * Complex.I) := by
      dsimp only [φg]; push_cast; ring
    rw [hexp, Complex.exp_neg, harg]
  let W : Matrix (Bool × Bool) (Bool × Bool) ℂ := ζ • U'
  have hW_u : W ∈ Matrix.unitaryGroup (Bool × Bool) ℂ := smul_mem_unitaryGroup hζ_norm hU'
  have hW_det : W.det = 1 := by
    dsimp only [W]
    rw [Matrix.det_smul, Fintype.card_prod, Fintype.card_bool]
    change ζ ^ 4 * U'.det = 1
    rw [hζ_pow4, inv_mul_cancel₀ hdet_ne]
  let W' : Matrix (Fin 4) (Fin 4) ℂ := magicMᴴ * W * magicM
  have hW'_u : W' ∈ Matrix.unitaryGroup (Fin 4) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
    have hWu : Wᴴ * W = 1 := Matrix.mem_unitaryGroup_iff'.mp hW_u
    calc W'ᴴ * W'
        = magicMᴴ * Wᴴ * (magicM * magicMᴴ) * W * magicM := by
            simp only [W', Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
              Matrix.mul_assoc]
      _ = magicMᴴ * (Wᴴ * W) * magicM := by
            rw [magicM_mul_conjTranspose, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hWu, Matrix.mul_one, magicM_conjTranspose_mul]
  have hW'_det : W'.det = 1 := by dsimp only [W']; rw [det_magicM_conj, hW_det]
  let S : Matrix (Fin 4) (Fin 4) ℂ := W'ᵀ * W'
  have hS_symm : Sᵀ = S := by simp [S, Matrix.transpose_mul]
  have hW't_u : W'ᵀ ∈ Matrix.unitaryGroup (Fin 4) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff']
    have h1 : W' * W'ᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hW'_u
    have htr := congrArg Matrix.transpose h1
    rw [Matrix.transpose_mul, Matrix.transpose_one] at htr
    have hct : (W'ᵀ)ᴴ = W'ᴴᵀ := by ext i j; simp [Matrix.conjTranspose_apply]
    rw [Matrix.star_eq_conjTranspose, hct]
    exact htr
  have hS_u : S ∈ Matrix.unitaryGroup (Fin 4) ℂ := Submonoid.mul_mem _ hW't_u hW'_u
  have hS_det : S.det = 1 := by simp [S, Matrix.det_mul, Matrix.det_transpose, hW'_det]
  obtain ⟨O2, lam, hO2_o, hO2_det, hlam_norm, hS_diag⟩ :=
    real_orth_diag_symm_unitary S hS_symm hS_u
  have hO2C_o : (O2.map Complex.ofReal)ᵀ * O2.map Complex.ofReal = 1 := by
    have h2 : (O2.map Complex.ofReal)ᵀ = O2ᵀ.map Complex.ofReal := by ext i j; rfl
    rw [h2, ← map_ofReal_mul, hO2_o]
    ext i j; by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  have hO2C_o' : O2.map Complex.ofReal * (O2.map Complex.ofReal)ᵀ = 1 :=
    mat_mul_eq_one_comm hO2C_o
  have hlam_prod : lam 0 * lam 1 * lam 2 * lam 3 = 1 := by
    have hdet := congrArg Matrix.det hS_diag
    rw [hS_det, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Fin.prod_univ_four] at hdet
    have hOdet : (O2.map Complex.ofReal).det = 1 := by rw [det_map_ofReal, hO2_det]; simp
    rw [Matrix.det_transpose, hOdet, one_mul, mul_one] at hdet
    exact hdet.symm
  -- Square roots `μ` of `lam` with `∏ μ = 1`.
  let μ0 : Fin 4 → ℂ := fun i => Complex.exp (((Complex.arg (lam i) / 2 : ℝ) : ℂ) * Complex.I)
  have hμ0_sq : ∀ i : Fin 4, μ0 i * μ0 i = lam i := by
    intro i
    dsimp only [μ0]
    rw [← Complex.exp_add]
    have he : ((Complex.arg (lam i) / 2 : ℝ) : ℂ) * Complex.I +
        ((Complex.arg (lam i) / 2 : ℝ) : ℂ) * Complex.I =
        (Complex.arg (lam i) : ℂ) * Complex.I := by push_cast; ring
    rw [he]
    have h := Complex.norm_mul_exp_arg_mul_I (lam i)
    rw [hlam_norm i, Complex.ofReal_one, one_mul] at h
    exact h
  have hμ0_norm : ∀ i : Fin 4, ‖μ0 i‖ = 1 := fun i =>
    Complex.norm_exp_ofReal_mul_I _
  have hμ0_prod_sq : (μ0 0 * μ0 1 * μ0 2 * μ0 3) ^ 2 = 1 := by
    have h : (μ0 0 * μ0 1 * μ0 2 * μ0 3) ^ 2 =
        (μ0 0 * μ0 0) * (μ0 1 * μ0 1) * (μ0 2 * μ0 2) * (μ0 3 * μ0 3) := by ring
    rw [h, hμ0_sq 0, hμ0_sq 1, hμ0_sq 2, hμ0_sq 3, hlam_prod]
  let μ : Fin 4 → ℂ := fun i =>
    if i = 3 ∧ μ0 0 * μ0 1 * μ0 2 * μ0 3 ≠ 1 then -μ0 3 else μ0 i
  have hμ_sq : ∀ i : Fin 4, μ i * μ i = lam i := by
    intro i
    dsimp only [μ]
    split_ifs with h
    · rw [h.1]; simp [hμ0_sq 3]
    · exact hμ0_sq i
  have hμ_norm : ∀ i : Fin 4, ‖μ i‖ = 1 := by
    intro i; dsimp only [μ]; split_ifs <;> simp [hμ0_norm]
  have hμ_prod : μ 0 * μ 1 * μ 2 * μ 3 = 1 := by
    rcases sq_eq_one_iff.mp hμ0_prod_sq with h1 | h1
    · have hnot : ¬ (μ0 0 * μ0 1 * μ0 2 * μ0 3 ≠ 1) := not_not.mpr h1
      simp only [μ, hnot, and_false, ↓reduceIte]
      exact h1
    · have hne1 : μ0 0 * μ0 1 * μ0 2 * μ0 3 ≠ 1 := by rw [h1]; norm_num
      have h0 : (0 : Fin 4) ≠ 3 := by decide
      have h1' : (1 : Fin 4) ≠ 3 := by decide
      have h2' : (2 : Fin 4) ≠ 3 := by decide
      have hm0 : μ 0 = μ0 0 := if_neg (fun h => h0 h.1)
      have hm1 : μ 1 = μ0 1 := if_neg (fun h => h1' h.1)
      have hm2 : μ 2 = μ0 2 := if_neg (fun h => h2' h.1)
      have hm3 : μ 3 = -μ0 3 := if_pos ⟨rfl, hne1⟩
      rw [hm0, hm1, hm2, hm3]
      linear_combination -h1
  let D : Matrix (Fin 4) (Fin 4) ℂ := Matrix.diagonal μ
  have hD_u : D ∈ Matrix.unitaryGroup (Fin 4) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
      Matrix.diagonal_mul_diagonal]
    ext i j
    simp only [Matrix.diagonal_apply, Matrix.one_apply, Pi.star_apply]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, Complex.star_def, Complex.conj_mul', hμ_norm i, one_pow,
        Complex.ofReal_one]
    · simp [hij]
  have hD_det : D.det = 1 := by rw [Matrix.det_diagonal, Fin.prod_univ_four]; exact hμ_prod
  have hD_sq : D * D = Matrix.diagonal lam := by
    rw [Matrix.diagonal_mul_diagonal]; congr 1; funext i; exact hμ_sq i
  let O1C : Matrix (Fin 4) (Fin 4) ℂ := W' * (O2.map Complex.ofReal)ᵀ * Dᴴ
  have hO2C_u : (O2.map Complex.ofReal)ᵀ ∈ Matrix.unitaryGroup (Fin 4) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
    have hct : ((O2.map Complex.ofReal)ᵀ)ᴴ = O2.map Complex.ofReal := by
      ext i j; simp [Matrix.conjTranspose_apply]
    rw [hct, hO2C_o']
  have hO1C_u : O1C ∈ Matrix.unitaryGroup (Fin 4) ℂ :=
    Submonoid.mul_mem _ (Submonoid.mul_mem _ hW'_u hO2C_u) (Unitary.star_mem hD_u)
  have hO1C_orth : O1Cᵀ * O1C = 1 := by
    have hDh : Dᴴ * D = 1 := Matrix.mem_unitaryGroup_iff'.mp hD_u
    have hDh' : D * Dᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hD_u
    have hDt : Dᴴᵀ = Dᴴ := by simp [D, Matrix.diagonal_conjTranspose]
    calc O1Cᵀ * O1C
        = Dᴴᵀ * O2.map Complex.ofReal * (W'ᵀ * W') * (O2.map Complex.ofReal)ᵀ * Dᴴ := by
            simp only [O1C, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      _ = Dᴴ * (O2.map Complex.ofReal * (O2.map Complex.ofReal)ᵀ) * Matrix.diagonal lam *
            (O2.map Complex.ofReal * (O2.map Complex.ofReal)ᵀ) * Dᴴ := by
            rw [hDt]; change Dᴴ * O2.map Complex.ofReal * S * (O2.map Complex.ofReal)ᵀ * Dᴴ = _
            rw [hS_diag]; simp only [Matrix.mul_assoc]
      _ = Dᴴ * (D * D) * Dᴴ := by rw [hO2C_o', Matrix.mul_one, Matrix.mul_one, ← hD_sq]
      _ = (Dᴴ * D) * (D * Dᴴ) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hDh, hDh', Matrix.mul_one]
  have hO1C_real : ∀ i j, (O1C i j).im = 0 := by
    have heq : O1Cᴴ = O1Cᵀ := by
      have h1 : O1Cᴴ * O1C = 1 := Matrix.mem_unitaryGroup_iff'.mp hO1C_u
      have h2 : O1C * O1Cᵀ = 1 := mat_mul_eq_one_comm hO1C_orth
      calc O1Cᴴ = O1Cᴴ * (O1C * O1Cᵀ) := by rw [h2, Matrix.mul_one]
        _ = (O1Cᴴ * O1C) * O1Cᵀ := by rw [← Matrix.mul_assoc]
        _ = O1Cᵀ := by rw [h1, Matrix.one_mul]
    intro i j
    have hij := congrFun (congrFun heq j) i
    simp only [Matrix.conjTranspose_apply, Matrix.transpose_apply, Complex.star_def] at hij
    have him := congrArg Complex.im hij
    simp only [Complex.conj_im] at him
    linarith
  let O1 : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i j => (O1C i j).re
  have hO1_map : O1.map Complex.ofReal = O1C := by
    ext i j; apply Complex.ext <;> simp [O1, hO1C_real]
  have hO1_o : O1ᵀ * O1 = 1 := by
    ext i j
    have hij := congrFun (congrFun hO1C_orth i) j
    rw [← hO1_map] at hij
    have h2 : (O1.map Complex.ofReal)ᵀ = O1ᵀ.map Complex.ofReal := by ext p q; rfl
    rw [h2, ← map_ofReal_mul] at hij
    have hre := congrArg Complex.re hij
    by_cases h : i = j <;> simpa [Matrix.one_apply, h] using hre
  have hO1_det : O1.det = 1 := by
    have hdetC : O1C.det = 1 := by
      have hO2det : (O2.map Complex.ofReal).det = 1 := by rw [det_map_ofReal, hO2_det]; simp
      simp only [O1C, Matrix.det_mul, Matrix.det_transpose, Matrix.det_conjTranspose,
        hW'_det, hO2det, hD_det, star_one, mul_one]
    have h2 : ((O1.det : ℝ) : ℂ) = 1 := by rw [← det_map_ofReal, hO1_map, hdetC]
    exact_mod_cast h2
  have hW'_factor : W' = O1.map Complex.ofReal * D * O2.map Complex.ofReal := by
    rw [hO1_map]
    have hDh : Dᴴ * D = 1 := Matrix.mem_unitaryGroup_iff'.mp hD_u
    symm
    calc O1C * D * O2.map Complex.ofReal
        = W' * (O2.map Complex.ofReal)ᵀ * (Dᴴ * D) * O2.map Complex.ofReal := by
            simp only [O1C, Matrix.mul_assoc]
      _ = W' * ((O2.map Complex.ofReal)ᵀ * O2.map Complex.ofReal) := by
            rw [hDh, Matrix.mul_one, Matrix.mul_assoc]
      _ = W' := by rw [hO2C_o, Matrix.mul_one]
  obtain ⟨c', hc', e', he', hO1_kron⟩ := so4_eq_magicM_kron O1 hO1_o hO1_det
  obtain ⟨a', ha', b', hb', hO2_kron⟩ := so4_eq_magicM_kron O2 hO2_o hO2_det
  -- Choose Vatan–Williams angles `(a_ang, b_ang, c_ang)` realizing `D`.
  let t0 : ℝ := Complex.arg (μ 0)
  let t1 : ℝ := Complex.arg (μ 1)
  let t3 : ℝ := Complex.arg (μ 3)
  let α : ℝ := (t0 + t1) / 2
  let β : ℝ := (t1 + t3) / 2
  let γ : ℝ := (t0 + t3) / 2
  let a_ang : ℝ := Real.pi / 2 - 2 * γ
  let b_ang : ℝ := 2 * β - Real.pi / 2
  let c_ang : ℝ := Real.pi / 2 - 2 * α
  let phase4 : ℂ := Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * Complex.I)
  have hphase4_norm : ‖phase4‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have ht0 : Complex.exp ((t0 : ℂ) * Complex.I) = μ 0 := by
    have h := Complex.norm_mul_exp_arg_mul_I (μ 0)
    rw [hμ_norm 0, Complex.ofReal_one, one_mul] at h; exact h
  have ht1 : Complex.exp ((t1 : ℂ) * Complex.I) = μ 1 := by
    have h := Complex.norm_mul_exp_arg_mul_I (μ 1)
    rw [hμ_norm 1, Complex.ofReal_one, one_mul] at h; exact h
  have ht3 : Complex.exp ((t3 : ℂ) * Complex.I) = μ 3 := by
    have h := Complex.norm_mul_exp_arg_mul_I (μ 3)
    rw [hμ_norm 3, Complex.ofReal_one, one_mul] at h; exact h
  have ht2 : Complex.exp ((-(t0 + t1 + t3 : ℝ) : ℂ) * Complex.I) = μ 2 := by
    have hne013 : μ 0 * μ 1 * μ 3 ≠ 0 := by
      intro h0
      have := congrArg (· * μ 2) h0
      rw [zero_mul] at this
      have h1 : μ 0 * μ 1 * μ 3 * μ 2 = 1 := by linear_combination hμ_prod
      rw [h1] at this
      exact one_ne_zero this
    have hmul : (μ 0 * μ 1 * μ 3) * Complex.exp ((-(t0 + t1 + t3 : ℝ) : ℂ) * Complex.I) = 1 := by
      rw [← ht0, ← ht1, ← ht3, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
      rw [show (t0 : ℂ) * Complex.I + (t1 : ℂ) * Complex.I + (t3 : ℂ) * Complex.I +
          (-(t0 + t1 + t3 : ℝ) : ℂ) * Complex.I = 0 by push_cast; ring, Complex.exp_zero]
    exact mul_left_cancel₀ hne013 (by rw [hmul]; linear_combination -hμ_prod)
  have hD_vw : D = phase4 • (magicMᴴ *
      (((1 : Matrix Bool Bool ℂ) ⊗ₖ phaseS) * cnotRev * (rz a_ang ⊗ₖ ry c_ang) * cnot *
        ((1 : Matrix Bool Bool ℂ) ⊗ₖ ry b_ang) * cnotRev * (phaseSᴴ ⊗ₖ (1 : Matrix Bool Bool ℂ))) *
      magicM) := by
    rw [vatan_williams_diag a_ang b_ang c_ang]
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [D, Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_apply, ↓reduceIte]
      fin_cases i
      · change μ 0 = phase4 * Complex.exp (((-(c_ang / 2) - b_ang / 2 - a_ang / 2 : ℝ) : ℂ) * Complex.I)
        dsimp only [phase4]
        rw [← Complex.exp_add, ← ht0]
        congr 1; dsimp only [a_ang, b_ang, c_ang, α, β, γ]; push_cast; ring
      · change μ 1 = phase4 * Complex.exp (((-(c_ang / 2) + b_ang / 2 + a_ang / 2 : ℝ) : ℂ) * Complex.I)
        dsimp only [phase4]
        rw [← Complex.exp_add, ← ht1]
        congr 1; dsimp only [a_ang, b_ang, c_ang, α, β, γ]; push_cast; ring
      · change μ 2 = phase4 * (-Complex.exp (((c_ang / 2 - b_ang / 2 + a_ang / 2 : ℝ) : ℂ) * Complex.I))
        dsimp only [phase4]
        rw [mul_neg, ← Complex.exp_add, ← ht2]
        have hneg : -Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * Complex.I +
            ((c_ang / 2 - b_ang / 2 + a_ang / 2 : ℝ) : ℂ) * Complex.I) =
            Complex.exp ((Real.pi : ℂ) * Complex.I +
              ((Real.pi / 4 : ℝ) : ℂ) * Complex.I +
              ((c_ang / 2 - b_ang / 2 + a_ang / 2 : ℝ) : ℂ) * Complex.I) := by
          simp only [Complex.exp_add, Complex.exp_pi_mul_I]; ring
        rw [hneg]
        have hper : (Real.pi : ℂ) * Complex.I +
            ((Real.pi / 4 : ℝ) : ℂ) * Complex.I +
            ((c_ang / 2 - b_ang / 2 + a_ang / 2 : ℝ) : ℂ) * Complex.I =
            ((-(t0 + t1 + t3 : ℝ) : ℂ) * Complex.I) +
              ((Real.pi : ℂ) * Complex.I + (Real.pi : ℂ) * Complex.I) := by
          dsimp only [a_ang, b_ang, c_ang, α, β, γ]; push_cast; ring
        rw [hper, Complex.exp_add, Complex.exp_add, Complex.exp_pi_mul_I]; ring
      · change μ 3 = phase4 * Complex.exp (((c_ang / 2 + b_ang / 2 - a_ang / 2 : ℝ) : ℂ) * Complex.I)
        dsimp only [phase4]
        rw [← Complex.exp_add, ← ht3]
        congr 1; dsimp only [a_ang, b_ang, c_ang, α, β, γ]; push_cast; ring
    · simp [D, hij]
  -- Absorb global phase and `phaseS`, `phaseSᴴ` into outer 1-qubit gates.
  let c_tot : Matrix Bool Bool ℂ := (star ζ * phase4) • c'
  let e_tot : Matrix Bool Bool ℂ := e' * phaseS
  let a_tot : Matrix Bool Bool ℂ := phaseSᴴ * a'
  let b_tot : Matrix Bool Bool ℂ := b'
  have hc_tot : c_tot ∈ Matrix.unitaryGroup Bool ℂ :=
    smul_mem_unitaryGroup (by rw [norm_mul, norm_star, hζ_norm, hphase4_norm, mul_one]) hc'
  have he_tot : e_tot ∈ Matrix.unitaryGroup Bool ℂ := Submonoid.mul_mem _ he' phaseS_mem_unitaryGroup
  have ha_tot : a_tot ∈ Matrix.unitaryGroup Bool ℂ :=
    Submonoid.mul_mem _ (Unitary.star_mem phaseS_mem_unitaryGroup) ha'
  have hb_tot : b_tot ∈ Matrix.unitaryGroup Bool ℂ := hb'
  have hU'_eq : U' =
      (c_tot ⊗ₖ e_tot) * cnotRev * (rz a_ang ⊗ₖ ry c_ang) * cnot *
        ((1 : Matrix Bool Bool ℂ) ⊗ₖ ry b_ang) * cnotRev * (a_tot ⊗ₖ b_tot) := by
    have hMM : magicM * magicMᴴ = 1 := magicM_mul_conjTranspose
    have hW_eq : W = magicM * W' * magicMᴴ := by
      simp only [W', Matrix.mul_assoc]
      calc W = 1 * W * 1 := by simp
        _ = (magicM * magicMᴴ) * W * (magicM * magicMᴴ) := by rw [hMM]
        _ = _ := by simp only [Matrix.mul_assoc]
    have hU'_W : U' = star ζ • W := by
      dsimp only [W]; rw [smul_smul, hζ_inv, one_smul]
    rw [hU'_W, hW_eq, hW'_factor, hO1_kron, hD_vw, hO2_kron]
    simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul]
    have hce : (c' ⊗ₖ e') * ((1 : Matrix Bool Bool ℂ) ⊗ₖ phaseS) = c' ⊗ₖ e_tot := by
      rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
    have hab : (phaseSᴴ ⊗ₖ (1 : Matrix Bool Bool ℂ)) * (a' ⊗ₖ b') = a_tot ⊗ₖ b_tot := by
      rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
    calc (star ζ * phase4) •
          (magicM *
            (magicMᴴ * (c' ⊗ₖ e') * magicM *
              (magicMᴴ *
                ((1 ⊗ₖ phaseS) * cnotRev * (rz a_ang ⊗ₖ ry c_ang) * cnot *
                  (1 ⊗ₖ ry b_ang) * cnotRev * (phaseSᴴ ⊗ₖ 1)) * magicM) *
              (magicMᴴ * (a' ⊗ₖ b') * magicM)) *
            magicMᴴ)
        = (star ζ * phase4) •
          ((magicM * magicMᴴ) * (c' ⊗ₖ e') * (magicM * magicMᴴ) *
            ((1 ⊗ₖ phaseS) * cnotRev * (rz a_ang ⊗ₖ ry c_ang) * cnot *
              (1 ⊗ₖ ry b_ang) * cnotRev * (phaseSᴴ ⊗ₖ 1)) *
            (magicM * magicMᴴ) * (a' ⊗ₖ b') * (magicM * magicMᴴ)) := by
              simp only [Matrix.mul_assoc]
      _ = (star ζ * phase4) •
          ((c' ⊗ₖ e') * (1 ⊗ₖ phaseS) * cnotRev * (rz a_ang ⊗ₖ ry c_ang) * cnot *
            (1 ⊗ₖ ry b_ang) * cnotRev * ((phaseSᴴ ⊗ₖ 1) * (a' ⊗ₖ b'))) := by
              rw [hMM]; simp only [Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
      _ = (star ζ * phase4) •
          ((c' ⊗ₖ e_tot) * cnotRev * (rz a_ang ⊗ₖ ry c_ang) * cnot *
            (1 ⊗ₖ ry b_ang) * cnotRev * (a_tot ⊗ₖ b_tot)) := by rw [hce, hab]
      _ = (c_tot ⊗ₖ e_tot) * cnotRev * (rz a_ang ⊗ₖ ry c_ang) * cnot *
            (1 ⊗ₖ ry b_ang) * cnotRev * (a_tot ⊗ₖ b_tot) := by
              simp only [c_tot, Matrix.smul_kronecker, Matrix.smul_mul]
  let circ : Circuit gateLib 2 :=
    [oneQApp a_tot ha_tot 0, oneQApp b_tot hb_tot 1,
     ⟨cnotGate, Or.inr rfl, revWires⟩,
     oneQApp (ry b_ang) (ry_mem_unitaryGroup b_ang) 1,
     ⟨cnotGate, Or.inr rfl, Function.Embedding.refl (Fin 2)⟩,
     oneQApp (rz a_ang) (rz_mem_unitaryGroup a_ang) 0,
     oneQApp (ry c_ang) (ry_mem_unitaryGroup c_ang) 1,
     ⟨cnotGate, Or.inr rfl, revWires⟩,
     oneQApp c_tot hc_tot 0, oneQApp e_tot he_tot 1]
  have hpair : ∀ (X Y : Matrix Bool Bool ℂ) (hX : X ∈ Matrix.unitaryGroup Bool ℂ)
      (hY : Y ∈ Matrix.unitaryGroup Bool ℂ),
      embedOp (oneQApp Y hY 1).gate.mat (oneQApp Y hY 1).wires *
      embedOp (oneQApp X hX 0).gate.mat (oneQApp X hX 0).wires =
        (X ⊗ₖ Y).submatrix qubits2Equiv qubits2Equiv := by
    intro X Y hX hY
    dsimp only [oneQApp]
    rw [embed_oneQ_1, embed_oneQ_0, ← submatrix_mul_equiv, ← Matrix.mul_kronecker_mul,
      Matrix.one_mul, Matrix.mul_one]
  refine ⟨circ, ?_, ?_⟩
  · have hsub := congrArg (fun M => M.submatrix qubits2Equiv qubits2Equiv) hU'_eq
    have hUsub : U'.submatrix qubits2Equiv qubits2Equiv = U := by ext y z; simp [U']
    rw [hUsub] at hsub
    rw [hsub]
    simp only [circ, Circuit.unitary, List.map_cons, List.map_nil, List.reverse_cons,
      List.reverse_nil, List.nil_append, List.cons_append, List.prod_cons, List.prod_nil, mul_one]
    have h1 := hpair c_tot e_tot hc_tot he_tot
    have h2 := hpair (rz a_ang) (ry c_ang) (rz_mem_unitaryGroup a_ang) (ry_mem_unitaryGroup c_ang)
    have h3 := hpair a_tot b_tot ha_tot hb_tot
    have h4 : embedOp (oneQApp (ry b_ang) (ry_mem_unitaryGroup b_ang) 1).gate.mat
        (oneQApp (ry b_ang) (ry_mem_unitaryGroup b_ang) 1).wires =
        ((1 : Matrix Bool Bool ℂ) ⊗ₖ ry b_ang).submatrix qubits2Equiv qubits2Equiv :=
      embed_oneQ_1 (ry b_ang)
    simp only [submatrix_mul_equiv]
    rw [← h1, ← h2, ← h3, ← h4, ← embed_cnot_refl, ← embed_cnot_rev]
    simp only [Matrix.mul_assoc]
  · simp [circ, cnotCount, oneQApp, Gate.ofMatrix1, cnotGate, Gate.ofMatrix2]

/-! ### Part 4: Lower bound `c₂ ≥ 3` via Makhlin–Shende local invariant on `SWAP` -/

private lemma cnotRev_eq_hadamard_cnot :
    cnotRev = (hadamard ⊗ₖ hadamard) * cnot * (hadamard ⊗ₖ hadamard) := by
  have h2i := sqrt2_inv_sq_complex
  have h2_4 : (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) ^ 4 = (1 / 4 : ℂ) := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, h2i]; norm_num
  ext ⟨a, b⟩ ⟨c, d⟩
  cases a <;> cases b <;> cases c <;> cases d <;>
    (simp [cnotRev, cnot, hadamard, Matrix.mul_apply, Matrix.kroneckerMap_apply,
      Fintype.sum_prod_type];
     try (ring_nf; simp only [h2i, h2_4]; ring))

private lemma hadamard_mem_unitaryGroup : hadamard ∈ Matrix.unitaryGroup Bool ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  have hsym : hadamardᴴ = hadamard := by
    ext a b; cases a <;> cases b <;> simp [hadamard, Matrix.conjTranspose_apply]
  rw [hsym, hadamard_mul_self]

private lemma kron_mem_unitaryGroup {a b : Matrix Bool Bool ℂ}
    (ha : a ∈ Matrix.unitaryGroup Bool ℂ) (hb : b ∈ Matrix.unitaryGroup Bool ℂ) :
    a ⊗ₖ b ∈ Matrix.unitaryGroup (Bool × Bool) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  have ha' : aᴴ * a = 1 := Matrix.mem_unitaryGroup_iff'.mp ha
  have hb' : bᴴ * b = 1 := Matrix.mem_unitaryGroup_iff'.mp hb
  have hct : (a ⊗ₖ b)ᴴ = aᴴ ⊗ₖ bᴴ := by
    ext ⟨i, j⟩ ⟨k, l⟩; simp [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply]
  rw [hct, ← Matrix.mul_kronecker_mul, ha', hb', Matrix.one_kronecker_one]

private lemma gateApp_unitary_form (g : GateApp gateLib 2) :
    (g.gate.arity ≠ 2 ∧ ∃ a ∈ Matrix.unitaryGroup Bool ℂ, ∃ b ∈ Matrix.unitaryGroup Bool ℂ,
      embedOp g.gate.mat g.wires = (a ⊗ₖ b).submatrix qubits2Equiv qubits2Equiv) ∨
    (g.gate.arity = 2 ∧ ∃ a ∈ Matrix.unitaryGroup Bool ℂ, ∃ b ∈ Matrix.unitaryGroup Bool ℂ,
      ∃ c ∈ Matrix.unitaryGroup Bool ℂ, ∃ e ∈ Matrix.unitaryGroup Bool ℂ,
      embedOp g.gate.mat g.wires = ((c ⊗ₖ e) * cnot * (a ⊗ₖ b)).submatrix qubits2Equiv qubits2Equiv) := by
  rcases g.mem with h1 | h2
  · left
    rcases h1 with ⟨har, hu⟩
    refine ⟨by omega, ?_⟩
    rcases g with ⟨⟨arity, mat⟩, mem, wires⟩
    dsimp only at har hu ⊢
    subst har
    let M : Matrix Bool Bool ℂ := mat.submatrix (fun b _ => b) (fun b _ => b)
    have hM_u : M ∈ Matrix.unitaryGroup Bool ℂ := by
      rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
      have hu' : matᴴ * mat = 1 := Matrix.mem_unitaryGroup_iff'.mp hu
      ext a b
      have h := congrFun (congrFun hu' (fun _ => a)) (fun _ => b)
      let he : Bool ≃ Qubits 1 :=
        ⟨fun x _ => x, fun y => y 0, fun _ => rfl, fun y => funext fun i => by rw [Fin.eq_zero i]⟩
      rw [Matrix.mul_apply, Fintype.sum_equiv he.symm
        (fun y => matᴴ (fun _ => a) y * mat y (fun _ => b))
        (fun x => Mᴴ a x * M x b) (fun y => by
          simp only [M, Matrix.conjTranspose_apply, Matrix.submatrix_apply]
          have hy : (fun (_ : Fin 1) => he.symm y) = y := funext fun i => by
            simp only [he, Equiv.coe_fn_symm_mk]; rw [Fin.eq_zero i]
          rw [hy])] at h
      rw [Matrix.mul_apply]
      by_cases hab : a = b
      · subst hab; simpa [Matrix.one_apply] using h
      · have hne : (fun (_ : Fin 1) => a) ≠ (fun (_ : Fin 1) => b) := fun h' => hab (congrFun h' 0)
        simpa [Matrix.one_apply, hab, hne] using h
    have hmat_eq : mat = (Gate.ofMatrix1 M).mat := by
      ext y z
      simp only [Gate.ofMatrix1, M, Matrix.submatrix_apply]
      congr 1 <;> funext i <;> rw [Fin.eq_zero i]
    have hw0 : wires = singleWire (wires 0) := by
      ext i; rw [Fin.eq_zero i]; rfl
    rw [hmat_eq, hw0]
    generalize hw : wires 0 = w
    fin_cases w
    · refine ⟨M, hM_u, 1, Submonoid.one_mem _, embed_oneQ_0 M⟩
    · refine ⟨1, Submonoid.one_mem _, M, hM_u, embed_oneQ_1 M⟩
  · right
    rcases g with ⟨gate, mem, wires⟩
    dsimp only at h2 ⊢
    subst h2
    refine ⟨rfl, ?_⟩
    have hw_cases : wires = Function.Embedding.refl (Fin 2) ∨ wires = revWires := by
      let w : Fin 2 ↪ Fin 2 := wires
      change w = Function.Embedding.refl (Fin 2) ∨ w = revWires
      have hne : w 0 ≠ w 1 := fun h => by
        have := w.injective h; exact absurd this (by decide)
      generalize h0 : w 0 = w0
      generalize h1 : w 1 = w1
      rw [h0, h1] at hne
      fin_cases w0 <;> fin_cases w1
      · exact absurd rfl hne
      · left; apply Function.Embedding.ext; intro i; fin_cases i
        · exact h0
        · exact h1
      · right; apply Function.Embedding.ext; intro i; fin_cases i
        · exact h0
        · exact h1
      · exact absurd rfl hne
    rcases hw_cases with rfl | rfl
    · refine ⟨1, Submonoid.one_mem _, 1, Submonoid.one_mem _, 1, Submonoid.one_mem _,
        1, Submonoid.one_mem _, ?_⟩
      rw [Matrix.one_kronecker_one, Matrix.one_mul, Matrix.mul_one, embed_cnot_refl]
    · refine ⟨hadamard, hadamard_mem_unitaryGroup, hadamard, hadamard_mem_unitaryGroup,
        hadamard, hadamard_mem_unitaryGroup, hadamard, hadamard_mem_unitaryGroup, ?_⟩
      rw [← cnotRev_eq_hadamard_cnot, embed_cnot_rev]

private lemma circuit_le_two_cnot_form (c : Circuit gateLib 2) (hc : cnotCount c ≤ 2) :
    (∃ a ∈ Matrix.unitaryGroup Bool ℂ, ∃ b ∈ Matrix.unitaryGroup Bool ℂ,
      c.unitary = (a ⊗ₖ b).submatrix qubits2Equiv qubits2Equiv) ∨
    (∃ a ∈ Matrix.unitaryGroup Bool ℂ, ∃ b ∈ Matrix.unitaryGroup Bool ℂ,
      ∃ c' ∈ Matrix.unitaryGroup Bool ℂ, ∃ e ∈ Matrix.unitaryGroup Bool ℂ,
      c.unitary = ((c' ⊗ₖ e) * cnot * (a ⊗ₖ b)).submatrix qubits2Equiv qubits2Equiv) ∨
    (∃ a ∈ Matrix.unitaryGroup Bool ℂ, ∃ b ∈ Matrix.unitaryGroup Bool ℂ,
      ∃ u ∈ Matrix.unitaryGroup Bool ℂ, ∃ v ∈ Matrix.unitaryGroup Bool ℂ,
      ∃ c' ∈ Matrix.unitaryGroup Bool ℂ, ∃ e ∈ Matrix.unitaryGroup Bool ℂ,
      c.unitary = ((c' ⊗ₖ e) * cnot * (u ⊗ₖ v) * cnot * (a ⊗ₖ b)).submatrix
        qubits2Equiv qubits2Equiv) := by
  have hstrong : ∀ (c : Circuit gateLib 2),
      (cnotCount c = 0 →
        ∃ a ∈ Matrix.unitaryGroup Bool ℂ, ∃ b ∈ Matrix.unitaryGroup Bool ℂ,
          c.unitary = (a ⊗ₖ b).submatrix qubits2Equiv qubits2Equiv) ∧
      (cnotCount c = 1 →
        ∃ a ∈ Matrix.unitaryGroup Bool ℂ, ∃ b ∈ Matrix.unitaryGroup Bool ℂ,
        ∃ c' ∈ Matrix.unitaryGroup Bool ℂ, ∃ e ∈ Matrix.unitaryGroup Bool ℂ,
          c.unitary = ((c' ⊗ₖ e) * cnot * (a ⊗ₖ b)).submatrix qubits2Equiv qubits2Equiv) ∧
      (cnotCount c = 2 →
        ∃ a ∈ Matrix.unitaryGroup Bool ℂ, ∃ b ∈ Matrix.unitaryGroup Bool ℂ,
        ∃ u ∈ Matrix.unitaryGroup Bool ℂ, ∃ v ∈ Matrix.unitaryGroup Bool ℂ,
        ∃ c' ∈ Matrix.unitaryGroup Bool ℂ, ∃ e ∈ Matrix.unitaryGroup Bool ℂ,
          c.unitary = ((c' ⊗ₖ e) * cnot * (u ⊗ₖ v) * cnot * (a ⊗ₖ b)).submatrix
            qubits2Equiv qubits2Equiv) := by
    intro c
    induction c with
    | nil =>
        refine ⟨fun _ => ⟨1, Submonoid.one_mem _, 1, Submonoid.one_mem _, ?_⟩,
          fun h => by simp [cnotCount] at h, fun h => by simp [cnotCount] at h⟩
        rw [Matrix.one_kronecker_one]
        ext y z; simp [Circuit.unitary, Matrix.one_apply, qubits2Equiv.injective.eq_iff]
    | cons g gs ih =>
        have hcons_u : Circuit.unitary (g :: gs) = Circuit.unitary gs * embedOp g.gate.mat g.wires := by
          simp [Circuit.unitary, List.map_cons, List.reverse_cons, List.prod_append]
        have hcons_cnt : cnotCount (g :: gs) =
            (if g.gate.arity = 2 then 1 else 0) + cnotCount gs := by
          simp [cnotCount, List.countP_cons]; split_ifs <;> omega
        rcases gateApp_unitary_form g with ⟨hne, ga, hga, gb, hgb, hgu⟩ |
          ⟨har, ga, hga, gb, hgb, gc, hgc, ge, hge, hgu⟩
        · have hcnt : cnotCount (g :: gs) = cnotCount gs := by
            rw [hcons_cnt, if_neg hne, zero_add]
          refine ⟨fun h0 => ?_, fun h1 => ?_, fun h2 => ?_⟩
          · obtain ⟨a, ha, b, hb, hgs⟩ := ih.1 (hcnt ▸ h0)
            refine ⟨a * ga, Submonoid.mul_mem _ ha hga, b * gb, Submonoid.mul_mem _ hb hgb, ?_⟩
            rw [hcons_u, hgs, hgu, ← submatrix_mul_equiv, ← Matrix.mul_kronecker_mul]
          · obtain ⟨a, ha, b, hb, c', hc', e, he, hgs⟩ := ih.2.1 (hcnt ▸ h1)
            refine ⟨a * ga, Submonoid.mul_mem _ ha hga, b * gb, Submonoid.mul_mem _ hb hgb,
              c', hc', e, he, ?_⟩
            rw [hcons_u, hgs, hgu, ← submatrix_mul_equiv, Matrix.mul_assoc,
              ← Matrix.mul_kronecker_mul]
          · obtain ⟨a, ha, b, hb, u, hu, v, hv, c', hc', e, he, hgs⟩ := ih.2.2 (hcnt ▸ h2)
            refine ⟨a * ga, Submonoid.mul_mem _ ha hga, b * gb, Submonoid.mul_mem _ hb hgb,
              u, hu, v, hv, c', hc', e, he, ?_⟩
            rw [hcons_u, hgs, hgu, ← submatrix_mul_equiv, Matrix.mul_assoc,
              ← Matrix.mul_kronecker_mul]
        · have hcnt : cnotCount (g :: gs) = 1 + cnotCount gs := by
            rw [hcons_cnt, if_pos har]
          refine ⟨fun h0 => by omega, fun h1 => ?_, fun h2 => ?_⟩
          · obtain ⟨a, ha, b, hb, hgs⟩ := ih.1 (by omega)
            refine ⟨ga, hga, gb, hgb, a * gc, Submonoid.mul_mem _ ha hgc,
              b * ge, Submonoid.mul_mem _ hb hge, ?_⟩
            rw [hcons_u, hgs, hgu, ← submatrix_mul_equiv, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
              ← Matrix.mul_kronecker_mul]
          · obtain ⟨a, ha, b, hb, c', hc', e, he, hgs⟩ := ih.2.1 (by omega)
            refine ⟨ga, hga, gb, hgb, a * gc, Submonoid.mul_mem _ ha hgc,
              b * ge, Submonoid.mul_mem _ hb hge, c', hc', e, he, ?_⟩
            rw [hcons_u, hgs, hgu, ← submatrix_mul_equiv]
            congr 1
            calc (c' ⊗ₖ e) * cnot * (a ⊗ₖ b) * ((gc ⊗ₖ ge) * cnot * (ga ⊗ₖ gb))
                = (c' ⊗ₖ e) * cnot * ((a ⊗ₖ b) * (gc ⊗ₖ ge)) * cnot * (ga ⊗ₖ gb) := by
                    simp only [Matrix.mul_assoc]
              _ = (c' ⊗ₖ e) * cnot * ((a * gc) ⊗ₖ (b * ge)) * cnot * (ga ⊗ₖ gb) := by
                    rw [← Matrix.mul_kronecker_mul]
  have hcases : cnotCount c = 0 ∨ cnotCount c = 1 ∨ cnotCount c = 2 := by omega
  rcases hcases with h0 | h1 | h2
  · exact Or.inl ((hstrong c).1 h0)
  · exact Or.inr (Or.inl ((hstrong c).2.1 h1))
  · exact Or.inr (Or.inr ((hstrong c).2.2 h2))

private def HasNonnegInv (M : Matrix (Bool × Bool) (Bool × Bool) ℂ) : Prop :=
  ∃ r : ℝ, 0 ≤ r ∧ (Mᵀ * (pauliY ⊗ₖ pauliY) * M * (pauliY ⊗ₖ pauliY)).trace ^ 2 = (r : ℂ) * M.det

private lemma det_bool_eq (a : Matrix Bool Bool ℂ) :
    a.det = a false false * a true true - a false true * a true false := by
  let e : Fin 2 ≃ Bool :=
    ⟨fun i => if i = 0 then false else true, fun b => if b then 1 else 0,
      fun i => by fin_cases i <;> rfl, fun b => by cases b <;> rfl⟩
  rw [← Matrix.det_submatrix_equiv_self e a, Matrix.det_fin_two]
  rfl

private lemma det_kron_bool (a b : Matrix Bool Bool ℂ) :
    (a ⊗ₖ b).det = a.det ^ 2 * b.det ^ 2 := by
  have hfact : a ⊗ₖ b = (a ⊗ₖ (1 : Matrix Bool Bool ℂ)) * ((1 : Matrix Bool Bool ℂ) ⊗ₖ b) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  rw [hfact, Matrix.det_mul]
  have h1 : (a ⊗ₖ (1 : Matrix Bool Bool ℂ)).det = a.det ^ 2 := by
    have hdet1 : (a ⊗ₖ (1 : Matrix Bool Bool ℂ)).det =
        ((a ⊗ₖ (1 : Matrix Bool Bool ℂ)).submatrix Prod.swap Prod.swap).det :=
      (Matrix.det_submatrix_equiv_self (Equiv.prodComm Bool Bool) _).symm
    -- Transport `Bool × Bool ≃ Bool ⊕ Bool` to use `Matrix.det_fromBlocks_zero₂₁`.
    let eSum : (Bool ⊕ Bool) ≃ (Bool × Bool) :=
      ⟨fun s => match s with | Sum.inl x => (false, x) | Sum.inr x => (true, x),
       fun p => if p.1 then Sum.inr p.2 else Sum.inl p.2,
       fun s => by cases s <;> rfl,
       fun p => by rcases p with ⟨x, y⟩; cases x <;> rfl⟩
    have hsw : ((a ⊗ₖ (1 : Matrix Bool Bool ℂ)).submatrix Prod.swap Prod.swap).submatrix eSum eSum =
        Matrix.fromBlocks a 0 0 a := by
      ext s t
      cases s <;> cases t <;>
        simp [eSum, Matrix.kroneckerMap_apply, Matrix.fromBlocks]
    rw [hdet1, ← Matrix.det_submatrix_equiv_self eSum, hsw, Matrix.det_fromBlocks_zero₂₁, sq]
  have h2 : ((1 : Matrix Bool Bool ℂ) ⊗ₖ b).det = b.det ^ 2 := by
    let eSum : (Bool ⊕ Bool) ≃ (Bool × Bool) :=
      ⟨fun s => match s with | Sum.inl x => (false, x) | Sum.inr x => (true, x),
       fun p => if p.1 then Sum.inr p.2 else Sum.inl p.2,
       fun s => by cases s <;> rfl,
       fun p => by rcases p with ⟨x, y⟩; cases x <;> rfl⟩
    have hsw : ((1 : Matrix Bool Bool ℂ) ⊗ₖ b).submatrix eSum eSum =
        Matrix.fromBlocks b 0 0 b := by
      ext s t
      cases s <;> cases t <;>
        simp [eSum, Matrix.kroneckerMap_apply, Matrix.fromBlocks]
    rw [← Matrix.det_submatrix_equiv_self eSum, hsw, Matrix.det_fromBlocks_zero₂₁, sq]
  rw [h1, h2]

private lemma transpose_mul_pauliY_mul (a : Matrix Bool Bool ℂ) :
    aᵀ * pauliY * a = a.det • pauliY := by
  rw [det_bool_eq]
  ext p q; cases p <;> cases q <;>
    simp [pauliY, Matrix.mul_apply, Fintype.sum_bool] <;> ring

private lemma mul_pauliY_mul_transpose (a : Matrix Bool Bool ℂ) :
    a * pauliY * aᵀ = a.det • pauliY := by
  rw [det_bool_eq]
  ext p q; cases p <;> cases q <;>
    simp [pauliY, Matrix.mul_apply, Fintype.sum_bool] <;> ring

private lemma hasNonnegInv_local_conj {M : Matrix (Bool × Bool) (Bool × Bool) ℂ}
    (hM : HasNonnegInv M) (a b c e : Matrix Bool Bool ℂ) :
    HasNonnegInv ((c ⊗ₖ e) * M * (a ⊗ₖ b)) := by
  rcases hM with ⟨r, hr, heq⟩
  refine ⟨r, hr, ?_⟩
  have hce : (c ⊗ₖ e)ᵀ * (pauliY ⊗ₖ pauliY) * (c ⊗ₖ e) = (c.det * e.det) • (pauliY ⊗ₖ pauliY) := by
    have ht : (c ⊗ₖ e)ᵀ = cᵀ ⊗ₖ eᵀ := by
      ext ⟨i, j⟩ ⟨k, l⟩; simp [Matrix.kroneckerMap_apply]
    rw [ht, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      transpose_mul_pauliY_mul c, transpose_mul_pauliY_mul e,
      Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul]
  have hab : (a ⊗ₖ b) * (pauliY ⊗ₖ pauliY) * (a ⊗ₖ b)ᵀ = (a.det * b.det) • (pauliY ⊗ₖ pauliY) := by
    have ht : (a ⊗ₖ b)ᵀ = aᵀ ⊗ₖ bᵀ := by
      ext ⟨i, j⟩ ⟨k, l⟩; simp [Matrix.kroneckerMap_apply]
    rw [ht, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      mul_pauliY_mul_transpose a, mul_pauliY_mul_transpose b,
      Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul]
  have htr : (((c ⊗ₖ e) * M * (a ⊗ₖ b))ᵀ * (pauliY ⊗ₖ pauliY) *
        ((c ⊗ₖ e) * M * (a ⊗ₖ b)) * (pauliY ⊗ₖ pauliY)).trace =
      (a.det * b.det * c.det * e.det) *
        (Mᵀ * (pauliY ⊗ₖ pauliY) * M * (pauliY ⊗ₖ pauliY)).trace := by
    calc (((c ⊗ₖ e) * M * (a ⊗ₖ b))ᵀ * (pauliY ⊗ₖ pauliY) *
            ((c ⊗ₖ e) * M * (a ⊗ₖ b)) * (pauliY ⊗ₖ pauliY)).trace
        = ((a ⊗ₖ b)ᵀ * (Mᵀ * ((c ⊗ₖ e)ᵀ * (pauliY ⊗ₖ pauliY) * (c ⊗ₖ e)) * M *
            (a ⊗ₖ b) * (pauliY ⊗ₖ pauliY))).trace := by
            simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = (Mᵀ * ((c ⊗ₖ e)ᵀ * (pauliY ⊗ₖ pauliY) * (c ⊗ₖ e)) * M *
            ((a ⊗ₖ b) * (pauliY ⊗ₖ pauliY) * (a ⊗ₖ b)ᵀ)).trace := by
            rw [Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
      _ = (Mᵀ * ((c.det * e.det) • (pauliY ⊗ₖ pauliY)) * M *
            ((a.det * b.det) • (pauliY ⊗ₖ pauliY))).trace := by rw [hce, hab]
      _ = (a.det * b.det * c.det * e.det) *
            (Mᵀ * (pauliY ⊗ₖ pauliY) * M * (pauliY ⊗ₖ pauliY)).trace := by
            simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
            ring
  rw [htr, mul_pow, heq, Matrix.det_mul, Matrix.det_mul, det_kron_bool, det_kron_bool]
  ring

private lemma hasNonnegInv_one : HasNonnegInv (1 : Matrix (Bool × Bool) (Bool × Bool) ℂ) := by
  refine ⟨16, by norm_num, ?_⟩
  have hYY : (pauliY ⊗ₖ pauliY) * (pauliY ⊗ₖ pauliY) = 1 := by
    have hY2 : pauliY * pauliY = 1 := by
      ext a b; cases a <;> cases b <;> simp [pauliY, Matrix.mul_apply]
    rw [← Matrix.mul_kronecker_mul, hY2, Matrix.one_kronecker_one]
  rw [Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one, hYY, Matrix.det_one, mul_one]
  simp [Matrix.trace, Matrix.diag, Fintype.sum_prod_type]
  norm_num

private lemma hasNonnegInv_cnot : HasNonnegInv cnot := by
  refine ⟨0, le_refl 0, ?_⟩
  have htr : (cnotᵀ * (pauliY ⊗ₖ pauliY) * cnot * (pauliY ⊗ₖ pauliY)).trace = 0 := by
    simp [Matrix.trace, Matrix.diag, cnot, pauliY, Matrix.mul_apply, Matrix.kroneckerMap_apply,
      Fintype.sum_prod_type]
  rw [htr]; simp

private lemma unitary_bool_entries {u : Matrix Bool Bool ℂ}
    (hu : u ∈ Matrix.unitaryGroup Bool ℂ) :
    u true true = u.det * star (u false false) ∧ u true false = -u.det * star (u false true) := by
  have hu1 : u * uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hu
  have h00 : u false false * star (u false false) + u false true * star (u false true) = 1 := by
    have h := congrFun (congrFun hu1 false) false
    simpa [Matrix.mul_apply, Fintype.sum_bool, Matrix.conjTranspose_apply, add_comm] using h
  have h10 : u true false * star (u false false) + u true true * star (u false true) = 0 := by
    have h := congrFun (congrFun hu1 true) false
    simpa [Matrix.mul_apply, Fintype.sum_bool, Matrix.conjTranspose_apply, add_comm] using h
  rw [det_bool_eq]
  constructor
  · linear_combination -u true true * h00 + u false true * h10
  · linear_combination u false false * h10 - u true false * h00

private lemma hasNonnegInv_two_cnot {u v : Matrix Bool Bool ℂ}
    (hu : u ∈ Matrix.unitaryGroup Bool ℂ) (hv : v ∈ Matrix.unitaryGroup Bool ℂ) :
    HasNonnegInv (cnot * (u ⊗ₖ v) * cnot) := by
  have hcYc : cnotᵀ * (pauliY ⊗ₖ pauliY) * cnot = -(pauliX ⊗ₖ pauliZ) := by
    ext ⟨a, b⟩ ⟨c, d⟩
    cases a <;> cases b <;> cases c <;> cases d <;>
      simp [cnot, pauliY, pauliX, pauliZ, Matrix.mul_apply, Matrix.kroneckerMap_apply,
        Fintype.sum_prod_type]
  have hcYc' : cnot * (pauliY ⊗ₖ pauliY) * cnotᵀ = -(pauliX ⊗ₖ pauliZ) := by
    have ht : cnotᵀ = cnot := by
      ext ⟨a, b⟩ ⟨c, d⟩
      cases a <;> cases b <;> cases c <;> cases d <;> simp [cnot]
    rw [ht]; simpa [ht] using hcYc
  have htr_fact :
      ((cnot * (u ⊗ₖ v) * cnot)ᵀ * (pauliY ⊗ₖ pauliY) * (cnot * (u ⊗ₖ v) * cnot) *
        (pauliY ⊗ₖ pauliY)).trace =
      (uᵀ * pauliX * u * pauliX).trace * (vᵀ * pauliZ * v * pauliZ).trace := by
    have htrans_kron : (u ⊗ₖ v)ᵀ = uᵀ ⊗ₖ vᵀ := by
      ext ⟨a, b⟩ ⟨c, d⟩; simp [Matrix.kroneckerMap_apply]
    calc ((cnot * (u ⊗ₖ v) * cnot)ᵀ * (pauliY ⊗ₖ pauliY) * (cnot * (u ⊗ₖ v) * cnot) *
            (pauliY ⊗ₖ pauliY)).trace
        = (cnotᵀ * ((u ⊗ₖ v)ᵀ * (cnotᵀ * (pauliY ⊗ₖ pauliY) * cnot) * (u ⊗ₖ v) *
            cnot * (pauliY ⊗ₖ pauliY))).trace := by
            simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = ((u ⊗ₖ v)ᵀ * (cnotᵀ * (pauliY ⊗ₖ pauliY) * cnot) * (u ⊗ₖ v) *
            (cnot * (pauliY ⊗ₖ pauliY) * cnotᵀ)).trace := by
            rw [Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
      _ = ((u ⊗ₖ v)ᵀ * (-(pauliX ⊗ₖ pauliZ)) * (u ⊗ₖ v) * (-(pauliX ⊗ₖ pauliZ))).trace := by
            rw [hcYc, hcYc']
      _ = ((uᵀ * pauliX * u * pauliX) ⊗ₖ (vᵀ * pauliZ * v * pauliZ)).trace := by
            simp only [Matrix.mul_neg, Matrix.neg_mul, neg_neg, htrans_kron,
              ← Matrix.mul_kronecker_mul]
      _ = (uᵀ * pauliX * u * pauliX).trace * (vᵀ * pauliZ * v * pauliZ).trace := by
            simp only [Matrix.trace, Matrix.diag, Matrix.kroneckerMap_apply, Fintype.sum_prod_type,
              ← Finset.mul_sum, ← Finset.sum_mul]
  -- Show `(uᵀ * X * u * X).trace = r₁ * u.det` for real `r₁`.
  obtain ⟨hu11, hu10⟩ := unitary_bool_entries hu
  let r₁ : ℝ := 2 * (‖u false false‖ ^ 2 - ‖u false true‖ ^ 2)
  have hr₁ : (uᵀ * pauliX * u * pauliX).trace = (r₁ : ℂ) * u.det := by
    have htr_u : (uᵀ * pauliX * u * pauliX).trace =
        2 * (u false false * u true true + u false true * u true false) := by
      simp [Matrix.trace, Matrix.diag, pauliX, Matrix.mul_apply, Fintype.sum_bool]; ring
    rw [htr_u, hu11, hu10]
    have h0 : u false false * star (u false false) = ((‖u false false‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have h1 : u false true * star (u false true) = ((‖u false true‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    dsimp only [r₁]
    push_cast at h0 h1 ⊢
    linear_combination 2 * u.det * h0 - 2 * u.det * h1
  -- Show `(vᵀ * Z * v * Z).trace = r₂ * v.det` for real `r₂`.
  obtain ⟨hv11, hv10⟩ := unitary_bool_entries hv
  have hvdet_norm : ‖v.det‖ = 1 := det_mem_unitary_norm hv
  have hvdet_star : star v.det * v.det = 1 := by
    rw [Complex.star_def, Complex.conj_mul', hvdet_norm]; simp
  let z₂ : ℂ := star v.det * (vᵀ * pauliZ * v * pauliZ).trace
  have hz₂_im : z₂.im = 0 := by
    have htr_v : (vᵀ * pauliZ * v * pauliZ).trace =
        v false false ^ 2 - v false true ^ 2 - v true false ^ 2 + v true true ^ 2 := by
      simp [Matrix.trace, Matrix.diag, pauliZ, Matrix.mul_apply, Fintype.sum_bool]; ring
    have hz_eq : z₂ =
        (star v.det * v false false ^ 2 + star (star v.det * v false false ^ 2)) -
        (star v.det * v false true ^ 2 + star (star v.det * v false true ^ 2)) := by
      dsimp only [z₂]
      rw [htr_v, hv11, hv10]
      simp only [star_mul, star_pow, star_star]
      linear_combination
        (v.det * star (v false false) ^ 2 - v.det * star (v false true) ^ 2) * hvdet_star
    have him : ∀ w : ℂ, (w + star w).im = 0 := fun w => by simp [Complex.star_def]
    rw [hz_eq, Complex.sub_im, him, him, sub_self]
  let r₂ : ℝ := z₂.re
  have hr₂ : (vᵀ * pauliZ * v * pauliZ).trace = (r₂ : ℂ) * v.det := by
    have hz_real : (r₂ : ℂ) = z₂ := Complex.ext rfl (by simp [hz₂_im])
    rw [hz_real]
    dsimp only [z₂]
    linear_combination -(vᵀ * pauliZ * v * pauliZ).trace * hvdet_star
  have hcnot_det : cnot.det = -1 := by
    have hc2 : cnot * cnot = 1 := by
      ext ⟨a, b⟩ ⟨c, d⟩; cases a <;> cases b <;> cases c <;> cases d <;>
        simp [cnot, Matrix.mul_apply, Fintype.sum_prod_type]
    -- Compute `cnot.det` directly by rewriting `cnot` as a `fromBlocks` of `1` and `pauliX`.
    let eSum : (Bool ⊕ Bool) ≃ (Bool × Bool) :=
      ⟨fun s => match s with | Sum.inl x => (false, x) | Sum.inr x => (true, x),
       fun p => if p.1 then Sum.inr p.2 else Sum.inl p.2,
       fun s => by cases s <;> rfl,
       fun p => by rcases p with ⟨x, y⟩; cases x <;> rfl⟩
    have hsw : cnot.submatrix eSum eSum = Matrix.fromBlocks 1 0 0 pauliX := by
      ext s t
      rcases s with a | a <;> rcases t with b | b <;> cases a <;> cases b <;>
        simp [eSum, cnot, pauliX, Matrix.fromBlocks]
    rw [← Matrix.det_submatrix_equiv_self eSum, hsw, Matrix.det_fromBlocks_zero₂₁,
      Matrix.det_one, one_mul, det_bool_eq]
    simp [pauliX]
  refine ⟨(r₁ * r₂) ^ 2, sq_nonneg _, ?_⟩
  rw [htr_fact, hr₁, hr₂, Matrix.det_mul, Matrix.det_mul, hcnot_det, det_kron_bool]
  push_cast
  ring

private lemma swapGate_mem_unitaryGroup : swapGate ∈ Matrix.unitaryGroup (Bool × Bool) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  ext ⟨a, b⟩ ⟨c, d⟩
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp [swapGate, Matrix.mul_apply, Fintype.sum_prod_type]

private lemma not_hasNonnegInv_swapGate : ¬ HasNonnegInv swapGate := by
  rintro ⟨r, hr, heq⟩
  have htr : (swapGateᵀ * (pauliY ⊗ₖ pauliY) * swapGate * (pauliY ⊗ₖ pauliY)).trace = 4 := by
    simp [Matrix.trace, Matrix.diag, swapGate, pauliY, Matrix.mul_apply, Matrix.kroneckerMap_apply,
      Fintype.sum_prod_type]
    norm_num
  have hdet : swapGate.det = -1 := by
    have hswap_eq : swapGate = cnotRev * cnot * cnotRev := by
      ext ⟨p, q⟩ ⟨r, s⟩
      cases p <;> cases q <;> cases r <;> cases s <;>
        simp [cnotRev, cnot, swapGate, Matrix.mul_apply, Fintype.sum_prod_type]
    have hcnot_det : cnot.det = -1 := by
      let eSum : (Bool ⊕ Bool) ≃ (Bool × Bool) :=
        ⟨fun s => match s with | Sum.inl x => (false, x) | Sum.inr x => (true, x),
         fun p => if p.1 then Sum.inr p.2 else Sum.inl p.2,
         fun s => by cases s <;> rfl,
         fun p => by rcases p with ⟨x, y⟩; cases x <;> rfl⟩
      have hsw : cnot.submatrix eSum eSum = Matrix.fromBlocks 1 0 0 pauliX := by
        ext s t
        rcases s with a | a <;> rcases t with b | b <;> cases a <;> cases b <;>
          simp [eSum, cnot, pauliX, Matrix.fromBlocks]
      rw [← Matrix.det_submatrix_equiv_self eSum, hsw, Matrix.det_fromBlocks_zero₂₁,
        Matrix.det_one, one_mul, det_bool_eq]
      simp [pauliX]
    have hcnotRev_det : cnotRev.det = -1 := by
      change (cnot.submatrix (Equiv.prodComm Bool Bool) (Equiv.prodComm Bool Bool)).det = -1
      rw [Matrix.det_submatrix_equiv_self, hcnot_det]
    rw [hswap_eq, Matrix.det_mul, Matrix.det_mul, hcnotRev_det, hcnot_det]
    norm_num
  rw [htr, hdet] at heq
  have hre := congrArg Complex.re heq
  norm_num at hre
  linarith

private lemma lower_bound_two_qubit :
    ∃ U ∈ Matrix.unitaryGroup (Qubits 2) ℂ,
      ∀ c : Circuit gateLib 2, c.unitary = U → 3 ≤ cnotCount c := by
  let U : Matrix (Qubits 2) (Qubits 2) ℂ := swapGate.submatrix qubits2Equiv qubits2Equiv
  refine ⟨U, submatrix_mem_unitaryGroup qubits2Equiv swapGate_mem_unitaryGroup, fun c hc => ?_⟩
  by_contra hlt
  have hle : cnotCount c ≤ 2 := by omega
  have heq_sub : ∀ M : Matrix (Bool × Bool) (Bool × Bool) ℂ,
      M.submatrix qubits2Equiv qubits2Equiv = U → M = swapGate := by
    intro M hM
    ext p q
    have := congrFun (congrFun hM (qubits2Equiv.symm p)) (qubits2Equiv.symm q)
    simpa [U, Matrix.submatrix_apply] using this
  apply not_hasNonnegInv_swapGate
  rcases circuit_le_two_cnot_form c hle with
    ⟨a, _, b, _, hcu⟩ | ⟨a, _, b, _, c', _, e, _, hcu⟩ |
    ⟨a, _, b, _, u, hu, v, hv, c', _, e, _, hcu⟩
  · have hswap := heq_sub _ (hcu.symm.trans hc)
    rw [← hswap]
    have h1 := hasNonnegInv_local_conj hasNonnegInv_one a b 1 1
    simpa [Matrix.one_kronecker_one] using h1
  · have hswap := heq_sub _ (hcu.symm.trans hc)
    rw [← hswap]
    exact hasNonnegInv_local_conj hasNonnegInv_cnot a b c' e
  · have hswap := heq_sub _ (hcu.symm.trans hc)
    rw [← hswap]
    have h1 := hasNonnegInv_local_conj (hasNonnegInv_two_cnot hu hv) a b c' e
    simpa only [Matrix.mul_assoc] using h1

end SolTwoQubitThreeCnot

theorem solution :
    (∀ U ∈ Matrix.unitaryGroup (Qubits 2) ℂ,
      ∃ c : Circuit gateLib 2, c.unitary = U ∧ cnotCount c ≤ 3) ∧
    (∃ U ∈ Matrix.unitaryGroup (Qubits 2) ℂ,
      ∀ c : Circuit gateLib 2, c.unitary = U → 3 ≤ cnotCount c) :=
  ⟨SolTwoQubitThreeCnot.upper_bound_two_qubit, SolTwoQubitThreeCnot.lower_bound_two_qubit⟩
