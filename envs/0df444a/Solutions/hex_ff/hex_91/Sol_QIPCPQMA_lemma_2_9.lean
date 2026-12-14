-- Prove2me | solution 1 for QIPCPQMA.lemma_2_9
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T12:29:19.037196+00:00
-- url     : https://prove2.me/submissions/7431d156-b4ea-4a70-bc5a-75a22532e6b8

import Definitions.hex_ac.hex_95.Def_QIPCPQMA_CSS

open Matrix

open QIPCPQMA

namespace P2M_ff91cf75

/-- Sylvester-type rank inequality for linear maps. -/
theorem finrank_range_comp_ge {K V W U : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [AddCommGroup W] [Module K W] [AddCommGroup U] [Module K U]
    (f : V →ₗ[K] W) (g : U →ₗ[K] V) :
    Module.finrank K (LinearMap.range f) + Module.finrank K (LinearMap.range g) ≤
      Module.finrank K (LinearMap.range (f ∘ₗ g)) + Module.finrank K V := by
  have h1 := LinearMap.finrank_range_add_finrank_ker f
  have h2 := LinearMap.finrank_range_add_finrank_ker (f.domRestrict (LinearMap.range g))
  rw [LinearMap.range_domRestrict, ← LinearMap.range_comp] at h2
  have h3 : Module.finrank K (LinearMap.ker (f.domRestrict (LinearMap.range g))) ≤
      Module.finrank K (LinearMap.ker f) := by
    rw [← Submodule.finrank_map_subtype_eq]
    apply Submodule.finrank_mono
    intro x hx
    obtain ⟨y, hy, rfl⟩ := hx
    simpa using hy
  omega

/-- Sylvester's rank inequality for matrices. -/
theorem rank_mul_ge {K : Type*} [Field K] {m n p : Type*} [Fintype n] [Fintype p]
    (A : Matrix m n K) (B : Matrix n p K) :
    A.rank + B.rank ≤ (A * B).rank + Fintype.card n := by
  have := finrank_range_comp_ge A.mulVecLin B.mulVecLin
  rw [← Matrix.mulVecLin_mul] at this
  simpa [Matrix.rank, Module.finrank_fintype_fun_eq_card] using this


/-- A square matrix whose columns span `ker H`. -/
theorem exists_kernel_matrix {K : Type*} [Field K] {c M : ℕ} (H : Matrix (Fin c) (Fin M) K) :
    ∃ P : Matrix (Fin M) (Fin M) K, H * P = 0 ∧
      P.rank = Module.finrank K (LinearMap.ker (Matrix.toLin' H)) := by
  obtain ⟨T, hT⟩ := Submodule.exists_isCompl (LinearMap.ker (Matrix.toLin' H))
  refine ⟨LinearMap.toMatrix' ((LinearMap.ker (Matrix.toLin' H)).projection T hT), ?_, ?_⟩
  · apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul, Matrix.toLin'_toMatrix']
    apply LinearMap.ext
    intro x
    have hx := Submodule.projection_apply_mem hT x
    rw [LinearMap.mem_ker] at hx
    simpa using hx
  · rw [Matrix.rank, ← Matrix.toLin'_apply', Matrix.toLin'_toMatrix', Submodule.range_projection]

/-- The core linear-algebra statement: dual families in `ker H_Z` and `ker H_X`. -/
theorem exists_dual_pair {K : Type*} [Field K] {cX cZ M : ℕ} (HX : Matrix (Fin cX) (Fin M) K)
    (HZ : Matrix (Fin cZ) (Fin M) K) (B : ℕ)
    (hB : B ≤ Module.finrank K (LinearMap.ker (Matrix.toLin' HX)) - HZ.rank) :
    ∃ F G : Matrix (Fin B) (Fin M) K, F * Gᵀ = 1 ∧ F * HZᵀ = 0 ∧ G * HXᵀ = 0 := by
  classical
  obtain ⟨P, hP, hPr⟩ := exists_kernel_matrix HZ
  obtain ⟨Q, hQ, hQr⟩ := exists_kernel_matrix HX
  have hsyl := rank_mul_ge Pᵀ Q
  rw [Matrix.rank_transpose, Fintype.card_fin] at hsyl
  have hnull := LinearMap.finrank_range_add_finrank_ker (Matrix.toLin' HZ)
  rw [Module.finrank_fin_fun] at hnull
  have hHZ : HZ.rank = Module.finrank K (LinearMap.range (Matrix.toLin' HZ)) := rfl
  have hle : B ≤ (Pᵀ * Q).rank := by omega
  obtain ⟨V, U, e, -, -, hVU⟩ := Matrix.exists_rank_normal_form (Pᵀ * Q)
  let ι : Fin B → Fin M := fun i => e.symm (Sum.inl (Fin.castLE hle i))
  refine ⟨(V * Pᵀ).submatrix ι id, (Uᵀ * Qᵀ).submatrix ι id, ?_, ?_, ?_⟩
  · have key : (V * Pᵀ) * (Uᵀ * Qᵀ)ᵀ = (Matrix.fromBlocks 1 0 0 0).submatrix e e := by
      rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_transpose, ← hVU]
      simp only [Matrix.mul_assoc]
    ext i j
    have := congrFun (congrFun key (ι i)) (ι j)
    simp only [Matrix.mul_apply, Matrix.transpose_apply] at this
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id] 
    rw [this]
    simp [ι, Matrix.one_apply, Fin.castLE_inj]
  · have h2 : (V * Pᵀ) * HZᵀ = 0 := by
      rw [Matrix.mul_assoc, ← Matrix.transpose_mul, hP, Matrix.transpose_zero, Matrix.mul_zero]
    ext i k
    have := congrFun (congrFun h2 (ι i)) k
    simpa [Matrix.mul_apply] using this
  · have h2 : (Uᵀ * Qᵀ) * HXᵀ = 0 := by
      rw [Matrix.mul_assoc, ← Matrix.transpose_mul, hQ, Matrix.transpose_zero, Matrix.mul_zero]
    ext i k
    have := congrFun (congrFun h2 (ι i)) k
    simpa [Matrix.mul_apply] using this


theorem sgn_zero' : sgn (0 : ZMod 2) = 1 := by simp [sgn]

theorem sgn_one' : sgn (1 : ZMod 2) = -1 := by
  have : (1 : ZMod 2) ≠ 0 := by decide
  simp [sgn, this]

theorem sgn_add' (a b : ZMod 2) : sgn (a + b) = sgn a * sgn b := by
  have h01 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  rcases h01 a with rfl | rfl <;> rcases h01 b with rfl | rfl
  · simp [sgn_zero']
  · simp [sgn_zero']
  · simp [sgn_zero']
  · rw [show (1 : ZMod 2) + 1 = 0 by decide, sgn_zero', sgn_one']; ring

theorem sgn_mul_self' (a : ZMod 2) : sgn a * sgn a = 1 := by
  unfold sgn
  split_ifs <;> ring

theorem pauliX_mul_pauliZ' {M : ℕ} (a b : F2Vec M) :
    pauliX a * pauliZ b = sgn (b ⬝ᵥ a) • (pauliZ b * pauliX a) := by
  ext y' y
  simp only [pauliZ, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.smul_apply, pauliX,
    Matrix.of_apply, smul_eq_mul]
  split_ifs with h
  · subst h
    rw [dotProduct_add, sgn_add']
    have := sgn_mul_self' (b ⬝ᵥ a)
    linear_combination (-(sgn (b ⬝ᵥ y))) * this
  · simp

theorem pauliX_comm' {M : ℕ} (a b : F2Vec M) : pauliX a * pauliX b = pauliX b * pauliX a := by
  ext y' y
  simp [pauliX, Matrix.mul_apply, add_right_comm]

theorem pauliZ_comm' {M : ℕ} (a b : F2Vec M) : pauliZ a * pauliZ b = pauliZ b * pauliZ a := by
  simp only [pauliZ, Matrix.diagonal_mul_diagonal, mul_comm]

end P2M_ff91cf75

theorem solution {cX cZ M B : ℕ} (HX : Matrix (Fin cX) (Fin M) (ZMod 2))
    (HZ : Matrix (Fin cZ) (Fin M) (ZMod 2)) (hcss : IsCSS HX HZ) (hB : B = logicalDim HX HZ) :
    ∃ F G : Matrix (Fin B) (Fin M) (ZMod 2), IsLogicalBasis HX HZ F G := by
  have hr : Module.finrank (ZMod 2) (LinearMap.range (Matrix.toLin' HZᵀ)) = HZ.rank := by
    rw [← Matrix.rank_transpose]; rfl
  have hB' : B ≤ Module.finrank (ZMod 2) (LinearMap.ker (Matrix.toLin' HX)) - HZ.rank := by
    rw [hB, logicalDim, hr]
  obtain ⟨F, G, hFG, hF, hG⟩ := P2M_ff91cf75.exists_dual_pair HX HZ B hB'
  have hdotFG : ∀ i j, F i ⬝ᵥ G j = if i = j then 1 else 0 := by
    intro i j
    have := congrFun (congrFun hFG i) j
    rw [Matrix.one_apply] at this
    rw [← this]; rfl
  have hdotF : ∀ i k, HZ k ⬝ᵥ F i = 0 := by
    intro i k
    have h1 : (F * HZᵀ) i k = F i ⬝ᵥ HZ k := rfl
    rw [dotProduct_comm, ← h1, hF, Matrix.zero_apply]
  have hdotG : ∀ j k, G j ⬝ᵥ HX k = 0 := by
    intro j k
    have h1 : (G * HXᵀ) j k = G j ⬝ᵥ HX k := rfl
    rw [← h1, hG, Matrix.zero_apply]
  refine ⟨F, G, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hF, hG⟩
  · rw [Fintype.linearIndependent_iff]
    intro g hg j
    have := congrArg (· ⬝ᵥ G j) hg
    simpa [sum_dotProduct, smul_dotProduct, hdotFG] using this
  · rw [Fintype.linearIndependent_iff]
    intro g hg i
    have := congrArg (F i ⬝ᵥ ·) hg
    simpa [dotProduct_sum, dotProduct_smul, hdotFG] using this
  · intro i k
    rw [P2M_ff91cf75.pauliX_mul_pauliZ', hdotF, P2M_ff91cf75.sgn_zero', one_smul]
  · intro i k
    exact P2M_ff91cf75.pauliX_comm' _ _
  · intro j k
    rw [P2M_ff91cf75.pauliX_mul_pauliZ' (HX k) (G j), hdotG, P2M_ff91cf75.sgn_zero', one_smul]
  · intro j k
    exact P2M_ff91cf75.pauliZ_comm' _ _
  · intro i j
    rw [P2M_ff91cf75.pauliX_mul_pauliZ', dotProduct_comm, hdotFG]
    split_ifs
    · rw [P2M_ff91cf75.sgn_one']
    · rw [P2M_ff91cf75.sgn_zero']
