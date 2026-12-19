-- Prove2me | solution 1 for RennerSymIndep.sym_iid_tail_trace_bound
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-18T16:25:36.98822+00:00
-- url     : https://prove2.me/submissions/b9abba89-c981-4501-93c4-c8b73797876f

import Mathlib
import Definitions.hex_13.hex_7a.Def_RennerSymIndep_Operators
import Definitions.hex_6d.hex_ee.Def_RennerSymIndep_SymSubspace
import Definitions.hex_3a.hex_63.Def_RennerSymIndep_IIDVectors
import Definitions.hex_d2.hex_8c.Def_RennerSymIndep_TypeClasses
import Definitions.hex_2d.hex_5e.Def_RennerSymIndep_Twirl
import Theorems.hex_e2.hex_65.Thm_RennerSymIndep_lemma_5

set_option autoImplicit false

open scoped Matrix ComplexOrder
open RennerSymIndep

private lemma inner_toEuclideanLin_conjTranspose {J : Type*} [Fintype J] [DecidableEq J]
    (A : Matrix J J ℂ) (u v : EuclideanSpace ℂ J) :
    @inner ℂ _ _ (Matrix.toEuclideanLin A u) v =
      @inner ℂ _ _ u (Matrix.toEuclideanLin Aᴴ v) := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, Matrix.toLpLin_apply,
    Matrix.mulVec, dotProduct, Pi.star_apply, star_sum, star_mul', Matrix.conjTranspose_apply,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

private lemma toEuclideanLin_mul_apply {J : Type*} [Fintype J] [DecidableEq J]
    (A B : Matrix J J ℂ) (u : EuclideanSpace ℂ J) :
    Matrix.toEuclideanLin (A * B) u = Matrix.toEuclideanLin A (Matrix.toEuclideanLin B u) := by
  apply WithLp.ofLp_injective 2
  simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]

private lemma euclid_norm_sq_eq_re_inner {J : Type*} [Fintype J] (u : EuclideanSpace ℂ J) :
    ‖u‖ ^ 2 = (@inner ℂ _ _ u u).re := by
  have h : @inner ℂ _ _ u u = ((‖u‖ ^ 2 : ℝ) : ℂ) := by
    simp [inner_self_eq_norm_sq_to_K]
  rw [h, Complex.ofReal_re]

private noncomputable def subspaceProj {J : Type*} [Fintype J] [DecidableEq J]
    (S : Submodule ℂ (EuclideanSpace ℂ J)) : Matrix J J ℂ :=
  Matrix.toEuclideanLin.symm (S.starProjection : EuclideanSpace ℂ J →ₗ[ℂ] _)

private lemma toEuclideanLin_subspaceProj {J : Type*} [Fintype J] [DecidableEq J]
    (S : Submodule ℂ (EuclideanSpace ℂ J)) (v : EuclideanSpace ℂ J) :
    Matrix.toEuclideanLin (subspaceProj S) v = S.starProjection v := by
  simp [subspaceProj]

private lemma starProjection_eq_zero_of_mem_orth {J : Type*} [Fintype J] [DecidableEq J]
    (S : Submodule ℂ (EuclideanSpace ℂ J)) {w : EuclideanSpace ℂ J} (hw : w ∈ Sᗮ) :
    S.starProjection w = 0 := by
  have h1 : @inner ℂ _ _ (S.starProjection w) w = 0 :=
    Submodule.inner_right_of_mem_orthogonal (Submodule.coe_mem _) hw
  have h2 : @inner ℂ _ _ (S.starProjection w) (Sᗮ.starProjection w) = 0 :=
    Submodule.inner_right_of_mem_orthogonal (Submodule.coe_mem _) (Submodule.coe_mem _)
  have hsplit := Submodule.starProjection_add_starProjection_orthogonal (K := S) w
  have hself : @inner ℂ _ _ (S.starProjection w) (S.starProjection w) = 0 := by
    have hsum : @inner ℂ _ _ (S.starProjection w) (S.starProjection w) +
        @inner ℂ _ _ (S.starProjection w) (Sᗮ.starProjection w) =
        @inner ℂ _ _ (S.starProjection w) w := by
      rw [← inner_add_right, hsplit]
    rw [h1, h2, add_zero] at hsum
    exact hsum
  exact inner_self_eq_zero.mp hself

private lemma subspaceProj_isHermitian {J : Type*} [Fintype J] [DecidableEq J]
    (S : Submodule ℂ (EuclideanSpace ℂ J)) :
    (subspaceProj S).IsHermitian := by
  rw [← Matrix.isSymmetric_toEuclideanLin_iff]
  intro u v
  rw [toEuclideanLin_subspaceProj, toEuclideanLin_subspaceProj]
  have hu := Submodule.starProjection_add_starProjection_orthogonal (K := S) u
  have hv := Submodule.starProjection_add_starProjection_orthogonal (K := S) v
  conv_lhs => rw [← hv]
  conv_rhs => rw [← hu]
  rw [inner_add_right, inner_add_left]
  have h1 : @inner ℂ _ _ (S.starProjection u) (Sᗮ.starProjection v) = 0 :=
    Submodule.inner_right_of_mem_orthogonal (Submodule.coe_mem _) (Submodule.coe_mem _)
  have h2 : @inner ℂ _ _ (Sᗮ.starProjection u) (S.starProjection v) = 0 :=
    Submodule.inner_left_of_mem_orthogonal (Submodule.coe_mem _) (Submodule.coe_mem _)
  rw [h1, h2, add_zero]

private lemma subspaceProj_idem {J : Type*} [Fintype J] [DecidableEq J]
    (S : Submodule ℂ (EuclideanSpace ℂ J)) :
    subspaceProj S * subspaceProj S = subspaceProj S := by
  apply Matrix.toEuclideanLin.injective
  refine LinearMap.ext fun v => ?_
  rw [toEuclideanLin_mul_apply, toEuclideanLin_subspaceProj, toEuclideanLin_subspaceProj]
  exact Submodule.starProjection_eq_self_iff.mpr (Submodule.coe_mem _)

private lemma posSemidef_rank_one_exists_vec {J : Type*} [Fintype J] [DecidableEq J]
    {ρ : Matrix J J ℂ} (hρ : ρ.PosSemidef) (hrank : ρ.rank = 1) :
    ∃ Ψ : EuclideanSpace ℂ J, ρ = Matrix.vecMulVec Ψ.ofLp (star Ψ.ofLp) := by
  let hH := hρ.isHermitian
  let U : Matrix J J ℂ := (hH.eigenvectorUnitary : Matrix J J ℂ)
  let lam := hH.eigenvalues
  let D : Matrix J J ℂ := Matrix.diagonal (RCLike.ofReal ∘ lam)
  have hU1 : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.2
  have hspec : ρ = U * D * Uᴴ := by
    simpa [U, D, Matrix.star_eq_conjTranspose, Matrix.mul_assoc] using hH.spectral_theorem
  have hrankD : D.rank = 1 := by
    have hle1 : ρ.rank ≤ D.rank := by
      rw [hspec]
      exact le_trans (Matrix.rank_mul_le_left (U * D) Uᴴ) (Matrix.rank_mul_le_right U D)
    have hle2 : D.rank ≤ ρ.rank := by
      have hD : D = Uᴴ * ρ * U := by
        calc D = 1 * D * 1 := by simp
          _ = (Uᴴ * U) * D * (Uᴴ * U) := by rw [hU1]
          _ = Uᴴ * (U * D * Uᴴ) * U := by simp [Matrix.mul_assoc]
          _ = Uᴴ * ρ * U := by rw [← hspec]
      rw [hD]
      exact le_trans (Matrix.rank_mul_le_left (Uᴴ * ρ) U) (Matrix.rank_mul_le_right Uᴴ ρ)
    omega
  let S : Finset J := Finset.univ.filter fun i => lam i ≠ 0
  have hrangeD : LinearMap.range D.mulVecLin =
      Submodule.span ℂ ((fun i : J => Pi.single i (1 : ℂ)) '' (S : Set J)) := by
    apply le_antisymm
    · rintro y ⟨w, rfl⟩
      have hy : D.mulVecLin w = ∑ i ∈ S, (lam i * w i) • (Pi.single i (1 : ℂ) : J → ℂ) := by
        ext j
        simp only [Matrix.mulVecLin_apply, Matrix.mulVec_diagonal, D, Function.comp_apply,
          RCLike.ofReal_eq_complex_ofReal, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
          Pi.single_apply, mul_ite, mul_one, mul_zero]
        by_cases hj : j ∈ S
        · simp [hj]
        · have h0 : lam j = 0 := by
            by_contra hne
            exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩)
          simp [hj, h0]
      rw [hy]
      refine Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ ?_
      exact Submodule.subset_span ⟨i, hi, rfl⟩
    · rw [Submodule.span_le]
      rintro _ ⟨i, hi, rfl⟩
      have hne : (lam i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Finset.mem_filter.mp hi).2
      refine ⟨Pi.single i (lam i : ℂ)⁻¹, ?_⟩
      ext j
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec_diagonal, D, Function.comp_apply,
        RCLike.ofReal_eq_complex_ofReal, Pi.single_apply]
      by_cases hji : j = i
      · subst hji; simp [mul_inv_cancel₀ hne]
      · simp [hji]
  have hli : LinearIndependent ℂ (fun i : S => (Pi.single i.1 (1 : ℂ) : J → ℂ)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have hi := congr_fun hg i.1
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one,
      mul_zero, Pi.zero_apply] at hi
    simpa [show ∃ x : S, x.1 = i.1 from ⟨i, rfl⟩] using hi
  have hcardS : S.card = 1 := by
    have hset : ((fun i : J => Pi.single i (1 : ℂ)) '' (S : Set J)) =
        Set.range (fun i : S => (Pi.single i.1 (1 : ℂ) : J → ℂ)) := by
      ext y; simp
    have hfin : D.rank = S.card := by
      rw [Matrix.rank, hrangeD, hset, finrank_span_eq_card hli, Fintype.card_coe]
    omega
  obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp hcardS
  have hlam0 : ∀ i : J, i ≠ i₀ → lam i = 0 := by
    intro i hne
    by_contra h
    have hm : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩
    rw [hi₀, Finset.mem_singleton] at hm
    exact hne hm
  let Ψ : EuclideanSpace ℂ J :=
    WithLp.toLp 2 fun x => (Real.sqrt (lam i₀) : ℂ) * U x i₀
  refine ⟨Ψ, ?_⟩
  rw [hspec]
  ext x y
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply, D,
    Function.comp_apply, RCLike.ofReal_eq_complex_ofReal, Matrix.vecMulVec_apply,
    Pi.star_apply, Ψ]
  have hsum1 : ∑ j : J, (∑ k : J, U x k * (if k = j then (lam k : ℂ) else 0)) * star (U y j) =
      ∑ j : J, U x j * (lam j : ℂ) * star (U y j) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [Finset.sum_ite_eq']
  rw [hsum1, Finset.sum_eq_single i₀]
  · have hsq : (Real.sqrt (lam i₀) : ℂ) * star (Real.sqrt (lam i₀) : ℂ) = (lam i₀ : ℂ) := by
      rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
        Real.mul_self_sqrt (hρ.eigenvalues_nonneg i₀)]
    rw [star_mul']
    linear_combination U x i₀ * star (U y i₀) * hsq.symm
  · intro j _ hne
    simp [hlam0 j hne]
  · intro h; exact absurd (Finset.mem_univ i₀) h

private lemma rankOneProj_exists_unit_vec {I : Type*} [Fintype I] [DecidableEq I]
    (ν : RankOneProj I) :
    ∃ φ : EuclideanSpace ℂ I, ‖φ‖ = 1 ∧ ν.1 = Matrix.vecMulVec φ.ofLp (star φ.ofLp) := by
  have hpsd : ν.1.PosSemidef := by
    have h : ν.1 = ν.1ᴴ * ν.1 := by rw [ν.2.1.eq, ν.2.2.1]
    rw [h]
    exact Matrix.posSemidef_conjTranspose_mul_self ν.1
  obtain ⟨φ, hφ⟩ := posSemidef_rank_one_exists_vec hpsd ν.2.2.2
  have hmul : ν.1 * ν.1 = ((‖φ‖ ^ 2 : ℝ) : ℂ) • ν.1 := by
    rw [hφ]
    ext x y
    simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Pi.star_apply, Matrix.smul_apply,
      smul_eq_mul]
    have h1 : ∑ z : I, φ.ofLp x * star (φ.ofLp z) * (φ.ofLp z * star (φ.ofLp y)) =
        (∑ z : I, star (φ.ofLp z) * φ.ofLp z) * (φ.ofLp x * star (φ.ofLp y)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun z _ => by ring
    rw [h1]
    have hnorm : ∑ z : I, star (φ.ofLp z) * φ.ofLp z = ((‖φ‖ ^ 2 : ℝ) : ℂ) := by
      have hi : ∑ z : I, star (φ.ofLp z) * φ.ofLp z = @inner ℂ _ _ φ φ := by
        simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply]
        exact Finset.sum_congr rfl fun z _ => mul_comm _ _
      rw [hi]
      simp [inner_self_eq_norm_sq_to_K]
    rw [hnorm]
  rw [ν.2.2.1] at hmul
  have hν_ne : ν.1 ≠ 0 := by
    intro h0
    have hrank0 : ν.1.rank = 0 := by rw [h0]; simp [Matrix.rank]
    have hr1 : ν.1.rank = 1 := ν.2.2.2
    omega
  have hsc : ((‖φ‖ ^ 2 : ℝ) : ℂ) = 1 := by
    by_contra hne
    apply hν_ne
    have hdiff : (((‖φ‖ ^ 2 : ℝ) : ℂ) - 1) • ν.1 = 0 := by
      rw [sub_smul, one_smul, ← hmul, sub_self]
    rcases smul_eq_zero.mp hdiff with h1 | h2
    · exact absurd (sub_eq_zero.mp h1) hne
    · exact h2
  have hnorm1 : ‖φ‖ = 1 := by
    have hsq : ‖φ‖ ^ 2 = 1 := Complex.ofReal_injective (by simpa using hsc)
    nlinarith [norm_nonneg φ]
  exact ⟨φ, hnorm1, hφ⟩

private def tensorBlock {I : Type*} {n k : ℕ}
    (A : Matrix (Fin n → I) (Fin n → I) ℂ) (B : Matrix (Fin k → I) (Fin k → I) ℂ) :
    Matrix (Fin (n + k) → I) (Fin (n + k) → I) ℂ :=
  fun x y =>
    A (fun i => x (Fin.castAdd k i)) (fun i => y (Fin.castAdd k i)) *
      B (fun j => x (Fin.natAdd n j)) (fun j => y (Fin.natAdd n j))

private def splitEquiv (I : Type*) (n k : ℕ) :
    (Fin (n + k) → I) ≃ (Fin n → I) × (Fin k → I) where
  toFun x := (fun i => x (Fin.castAdd k i), fun j => x (Fin.natAdd n j))
  invFun p := Fin.append p.1 p.2
  left_inv x := by
    funext t
    refine Fin.addCases (fun i => ?_) (fun j => ?_) t
    · simp [Fin.append_left]
    · simp [Fin.append_right]
  right_inv p := by
    ext i
    · simp [Fin.append_left]
    · simp [Fin.append_right]

private lemma tensorBlock_mul {I : Type*} [Fintype I] {n k : ℕ}
    (A₁ A₂ : Matrix (Fin n → I) (Fin n → I) ℂ)
    (B₁ B₂ : Matrix (Fin k → I) (Fin k → I) ℂ) :
    tensorBlock (A₁ * A₂) (B₁ * B₂) = tensorBlock A₁ B₁ * tensorBlock A₂ B₂ := by
  ext x y
  simp only [tensorBlock, Matrix.mul_apply]
  rw [Finset.sum_mul_sum]
  symm
  refine (Equiv.sum_comp (splitEquiv I n k).symm _).symm.trans ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  simp only [splitEquiv, Equiv.coe_fn_symm_mk, Fin.append_left, Fin.append_right]
  ring

private lemma tensorBlock_conjTranspose {I : Type*} {n k : ℕ}
    (A : Matrix (Fin n → I) (Fin n → I) ℂ) (B : Matrix (Fin k → I) (Fin k → I) ℂ) :
    (tensorBlock A B)ᴴ = tensorBlock Aᴴ Bᴴ := by
  ext x y
  simp [tensorBlock, Matrix.conjTranspose_apply]

private lemma tensorBlock_one_one {I : Type*} [DecidableEq I] {n k : ℕ} :
    tensorBlock (1 : Matrix (Fin n → I) (Fin n → I) ℂ)
      (1 : Matrix (Fin k → I) (Fin k → I) ℂ) = 1 := by
  ext x y
  simp only [tensorBlock, Matrix.one_apply]
  have hiff : ((fun i => x (Fin.castAdd k i)) = (fun i => y (Fin.castAdd k i)) ∧
      (fun j => x (Fin.natAdd n j)) = (fun j => y (Fin.natAdd n j))) ↔ x = y := by
    constructor
    · rintro ⟨h1, h2⟩
      funext t
      refine Fin.addCases (fun i => congr_fun h1 i) (fun j => congr_fun h2 j) t
    · intro h; subst h; exact ⟨rfl, rfl⟩
  by_cases hxy : x = y
  · subst hxy; simp
  · rw [if_neg hxy]
    have hnot := fun h => hxy (hiff.mp h)
    by_cases h1 : (fun i => x (Fin.castAdd k i)) = (fun i => y (Fin.castAdd k i))
    · have h2 : (fun j => x (Fin.natAdd n j)) ≠ (fun j => y (Fin.natAdd n j)) :=
        fun h2 => hnot ⟨h1, h2⟩
      simp [h1, h2]
    · simp [h1]

private lemma tensorPow_mul {I : Type*} [Fintype I] (A B : Matrix I I ℂ) (m : ℕ) :
    tensorPow (A * B) m = tensorPow A m * tensorPow B m := by
  ext x y
  simp only [tensorPow, Matrix.mul_apply]
  rw [Fintype.prod_sum (fun (i : Fin m) (z : I) => A (x i) z * B z (y i))]
  exact Finset.sum_congr rfl fun z _ => Finset.prod_mul_distrib

private lemma tensorPow_conjTranspose {I : Type*} (A : Matrix I I ℂ) (m : ℕ) :
    (tensorPow A m)ᴴ = tensorPow Aᴴ m := by
  ext x y
  simp [tensorPow, Matrix.conjTranspose_apply, star_prod]

private lemma tensorPow_vecMulVec {I : Type*} (v : I → ℂ) (m : ℕ) :
    tensorPow (Matrix.vecMulVec v (star v)) m =
      Matrix.vecMulVec (fun x : Fin m → I => ∏ i, v (x i))
        (star fun x : Fin m → I => ∏ i, v (x i)) := by
  ext x y
  simp [tensorPow, Matrix.vecMulVec_apply, Pi.star_apply, star_prod, Finset.prod_mul_distrib]

private lemma add_one_mul_choose_succ :
    ∀ n a : ℕ, (a + 1) * (n + 1).choose (a + 1) = (n + 1) * n.choose a := by
  intro n
  induction n with
  | zero =>
    intro a
    cases a with
    | zero => simp
    | succ b =>
      simp [Nat.choose_eq_zero_of_lt (by omega : 1 < b + 2)]
  | succ m ih =>
    intro a
    cases a with
    | zero => simp
    | succ b =>
      have hL : (m + 1 + 1).choose (b + 1 + 1) = (m + 1).choose (b + 1) + (m + 1).choose (b + 1 + 1) :=
        Nat.choose_succ_succ (m + 1) (b + 1)
      have hR : (m + 1).choose (b + 1) = m.choose b + m.choose (b + 1) :=
        Nat.choose_succ_succ m b
      have h1 := ih b
      have h2 := ih (b + 1)
      rw [hL]
      calc (b + 1 + 1) * ((m + 1).choose (b + 1) + (m + 1).choose (b + 1 + 1))
          = (b + 1) * (m + 1).choose (b + 1) + (m + 1).choose (b + 1) +
              (b + 1 + 1) * (m + 1).choose (b + 1 + 1) := by ring
        _ = (m + 1) * m.choose b + (m + 1).choose (b + 1) + (m + 1) * m.choose (b + 1) := by
              rw [h1, h2]
        _ = (m + 1) * (m.choose b + m.choose (b + 1)) + (m + 1).choose (b + 1) := by ring
        _ = (m + 1) * (m + 1).choose (b + 1) + (m + 1).choose (b + 1) := by rw [← hR]
        _ = (m + 1 + 1) * (m + 1).choose (b + 1) := by ring

private lemma choose_ratio_le (n a : ℕ) (ha : a ≤ n) :
    ∀ k : ℕ, ((n.choose a : ℝ) / ((n + k).choose (a + k) : ℝ)) ≤
      (((a + k : ℕ) : ℝ) / ((n + k : ℕ) : ℝ)) ^ k := by
  intro k
  induction k with
  | zero =>
    have hpos : (0 : ℝ) < (n.choose a : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos ha)
    simp [div_self hpos.ne']
  | succ k ih =>
    have hle1 : a + k ≤ n + k := by omega
    have hle2 : a + (k + 1) ≤ n + (k + 1) := by omega
    have hpos1 : (0 : ℝ) < ((n + k).choose (a + k) : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos hle1)
    have hpos2 : (0 : ℝ) < ((n + (k + 1)).choose (a + (k + 1)) : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos hle2)
    have hsucc_nat : (a + (k + 1)) * (n + (k + 1)).choose (a + (k + 1)) =
        (n + (k + 1)) * (n + k).choose (a + k) := by
      simpa [Nat.add_assoc] using add_one_mul_choose_succ (n + k) (a + k)
    have hstep : (((n + k).choose (a + k) : ℝ) / ((n + (k + 1)).choose (a + (k + 1)) : ℝ)) =
        (((a + (k + 1) : ℕ) : ℝ) / ((n + (k + 1) : ℕ) : ℝ)) := by
      have hcast : (((a + (k + 1) : ℕ) : ℝ) * ((n + (k + 1)).choose (a + (k + 1)) : ℝ)) =
          (((n + (k + 1) : ℕ) : ℝ) * ((n + k).choose (a + k) : ℝ)) := by
        exact_mod_cast hsucc_nat
      have hn_pos : (0 : ℝ) < ((n + (k + 1) : ℕ) : ℝ) := by positivity
      rw [div_eq_div_iff hpos2.ne' hn_pos.ne']
      linarith
    have hmono : (((a + k : ℕ) : ℝ) / ((n + k : ℕ) : ℝ)) ≤
        (((a + (k + 1) : ℕ) : ℝ) / ((n + (k + 1) : ℕ) : ℝ)) := by
      by_cases hnk : n + k = 0
      · have ha0 : a = 0 := by omega
        have hk0 : k = 0 := by omega
        subst ha0; subst hk0
        simp [hnk]
        positivity
      · have h1 : (0 : ℝ) < ((n + k : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hnk)
        have h2 : (0 : ℝ) < ((n + (k + 1) : ℕ) : ℝ) := by positivity
        rw [div_le_div_iff₀ h1 h2]
        have hle_r : (a : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr ha
        push_cast
        nlinarith
    have hpow_le : (((a + k : ℕ) : ℝ) / ((n + k : ℕ) : ℝ)) ^ k ≤
        (((a + (k + 1) : ℕ) : ℝ) / ((n + (k + 1) : ℕ) : ℝ)) ^ k :=
      pow_le_pow_left₀ (by positivity) hmono k
    have hfactor : ((n.choose a : ℝ) / ((n + (k + 1)).choose (a + (k + 1)) : ℝ)) =
        ((n.choose a : ℝ) / ((n + k).choose (a + k) : ℝ)) *
        (((n + k).choose (a + k) : ℝ) / ((n + (k + 1)).choose (a + (k + 1)) : ℝ)) := by
      field_simp [hpos1.ne', hpos2.ne']
    rw [hfactor, hstep, pow_succ]
    exact mul_le_mul (le_trans ih hpow_le) le_rfl (by positivity) (by positivity)

private lemma choose_le_pow_of_ge_two {k d : ℕ} (hk : 2 ≤ k) (hd : 1 ≤ d) :
    ((k + d - 1).choose k : ℝ) ≤ (k : ℝ) ^ d := by
  have hnat : (k + d - 1).choose k ≤ k ^ d := by
    obtain ⟨d', rfl⟩ := Nat.exists_eq_add_of_le' hd
    induction d' with
    | zero =>
      simp
      omega
    | succ m ih =>
      cases m with
      | zero =>
        have h1 : k + (0 + 1 + 1) - 1 = k + 1 := by omega
        rw [h1, Nat.choose_succ_self_right]
        have : k + 1 ≤ k * k := by nlinarith
        simpa [pow_succ] using this
      | succ m' =>
        have ih' : (k + (m' + 1 + 1) - 1).choose k ≤ k ^ (m' + 1 + 1) := ih (by omega)
        have h1 : k + (m' + 1 + 1 + 1) - 1 = (k + (m' + 1 + 1) - 1) + 1 := by omega
        have hstep : (m' + 2) * ((k + (m' + 1 + 1) - 1) + 1).choose k =
            ((k + (m' + 1 + 1) - 1) + 1) * (k + (m' + 1 + 1) - 1).choose k := by
          have h := add_one_mul_choose_succ (k + (m' + 1 + 1) - 1) (m' + 1)
          have hsym1 : (k + (m' + 1 + 1) - 1).choose (m' + 1) =
              (k + (m' + 1 + 1) - 1).choose k := by
            rw [← Nat.choose_symm (by omega)]
            congr 1; omega
          have hsym2 : ((k + (m' + 1 + 1) - 1) + 1).choose (m' + 1 + 1) =
              ((k + (m' + 1 + 1) - 1) + 1).choose k := by
            rw [← Nat.choose_symm (by omega)]
            congr 1; omega
          rw [hsym1, hsym2] at h
          exact h
        have hle_mul : ((k + (m' + 1 + 1) - 1) + 1) ≤ (m' + 2) * k := by
          have hval : (k + (m' + 1 + 1) - 1) + 1 = k + m' + 2 := by omega
          rw [hval]
          nlinarith
        rw [h1]
        have hmul : (m' + 2) * ((k + (m' + 1 + 1) - 1) + 1).choose k ≤
            (m' + 2) * (k ^ (m' + 1 + 1 + 1)) := by
          calc (m' + 2) * ((k + (m' + 1 + 1) - 1) + 1).choose k
              = ((k + (m' + 1 + 1) - 1) + 1) * (k + (m' + 1 + 1) - 1).choose k := hstep
            _ ≤ ((m' + 2) * k) * (k ^ (m' + 1 + 1)) :=
                Nat.mul_le_mul hle_mul ih'
            _ = (m' + 2) * (k ^ (m' + 1 + 1 + 1)) := by
                rw [pow_succ]; ring
        exact Nat.le_of_mul_le_mul_left hmul (by omega)
  exact_mod_cast hnat

private lemma card_typeSet_last_zero_ratio {d n k : ℕ} (hd : 0 < d)
    (lam : TypeClass d (n + k)) (hlam0 : k ≤ lam.1 ⟨0, hd⟩) :
    (((typeSet lam).filter fun b => ∀ j : Fin k, b (Fin.natAdd n j) = ⟨0, hd⟩).card : ℝ) /
      ((typeSet lam).card : ℝ) =
      ((n.choose (lam.1 ⟨0, hd⟩ - k) : ℝ) / ((n + k).choose (lam.1 ⟨0, hd⟩) : ℝ)) := by
  classical
  let z0 : Fin d := ⟨0, hd⟩
  let m : ℕ := lam.1 z0
  have hm_le : m ≤ n + k := by
    have hle : lam.1 z0 ≤ ∑ c : Fin d, lam.1 c :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ z0)
    simpa [m, lam.2] using hle
  let Z : (Fin (n + k) → Fin d) → Finset (Fin (n + k)) :=
    fun b => Finset.univ.filter fun i => b i = z0
  let fiber (S : Finset (Fin (n + k))) : Finset (Fin (n + k) → Fin d) :=
    (typeSet lam).filter fun b => Z b = S
  have hfiber_eq : ∀ S₁ S₂ : Finset (Fin (n + k)),
      S₁.card = m → S₂.card = m → (fiber S₁).card = (fiber S₂).card := by
    intro S₁ S₂ hS₁ hS₂
    have hcard_in : Fintype.card {i : Fin (n + k) // i ∈ S₁} =
        Fintype.card {i : Fin (n + k) // i ∈ S₂} := by
      simp [Fintype.card_subtype, hS₁, hS₂]
    have hcard_out : Fintype.card {i : Fin (n + k) // i ∉ S₁} =
        Fintype.card {i : Fin (n + k) // i ∉ S₂} := by
      have hc1 : S₁ᶜ.card = (n + k) - m := by
        have := Finset.card_add_card_compl S₁
        simp only [Fintype.card_fin, hS₁] at this
        omega
      have hc2 : S₂ᶜ.card = (n + k) - m := by
        have := Finset.card_add_card_compl S₂
        simp only [Fintype.card_fin, hS₂] at this
        omega
      have h1 : Fintype.card {i : Fin (n + k) // i ∉ S₁} = S₁ᶜ.card := by
        rw [Fintype.card_subtype]; congr 1; ext i; simp
      have h2 : Fintype.card {i : Fin (n + k) // i ∉ S₂} = S₂ᶜ.card := by
        rw [Fintype.card_subtype]; congr 1; ext i; simp
      rw [h1, h2, hc1, hc2]
    let e_in : {i : Fin (n + k) // i ∈ S₁} ≃ {i : Fin (n + k) // i ∈ S₂} :=
      Fintype.equivOfCardEq hcard_in
    let e_out : {i : Fin (n + k) // i ∉ S₁} ≃ {i : Fin (n + k) // i ∉ S₂} :=
      Fintype.equivOfCardEq hcard_out
    let π : Equiv.Perm (Fin (n + k)) :=
      { toFun := fun i => if h : i ∈ S₁ then (e_in ⟨i, h⟩).1 else (e_out ⟨i, h⟩).1
        invFun := fun j => if h : j ∈ S₂ then (e_in.symm ⟨j, h⟩).1 else (e_out.symm ⟨j, h⟩).1
        left_inv := fun i => by
          by_cases h : i ∈ S₁
          · simp [h, (e_in ⟨i, h⟩).2]
          · simp [h, (e_out ⟨i, h⟩).2]
        right_inv := fun j => by
          by_cases h : j ∈ S₂
          · simp [h, (e_in.symm ⟨j, h⟩).2]
          · simp [h, (e_out.symm ⟨j, h⟩).2] }
    have hπ_mem : ∀ i, i ∈ S₁ ↔ π i ∈ S₂ := by
      intro i
      by_cases h : i ∈ S₁
      · simp [π, h, (e_in ⟨i, h⟩).2]
      · simp [π, h, (e_out ⟨i, h⟩).2]
    refine Finset.card_bij (fun b _ => b ∘ ⇑π⁻¹) ?_ ?_ ?_
    · intro b hb
      rcases Finset.mem_filter.mp hb with ⟨hb_ts, hbZ⟩
      refine Finset.mem_filter.mpr ⟨?_, ?_⟩
      · simp only [typeSet, Finset.mem_filter, Finset.mem_univ, true_and] at hb_ts ⊢
        intro c
        rw [← hb_ts c]
        have heq : {i : Fin (n + k) // b (π⁻¹ i) = c} ≃ {i : Fin (n + k) // b i = c} :=
          { toFun := fun i => ⟨π⁻¹ i.1, i.2⟩
            invFun := fun i => ⟨π i.1, by simpa using i.2⟩
            left_inv := fun i => by apply Subtype.ext; simp
            right_inv := fun i => by apply Subtype.ext; simp }
        simpa [Fintype.card_subtype] using Fintype.card_congr heq
      · ext j
        simp only [Z, Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply]
        have h1 : b (π⁻¹ j) = z0 ↔ π⁻¹ j ∈ S₁ := by
          rw [← hbZ]; simp [Z]
        rw [h1, hπ_mem]
        simp
    · intro b₁ _ b₂ _ h
      funext i
      have := congr_fun h (π i)
      simpa using this
    · intro b hb
      rcases Finset.mem_filter.mp hb with ⟨hb_ts, hbZ⟩
      refine ⟨b ∘ ⇑π, Finset.mem_filter.mpr ⟨?_, ?_⟩, by funext i; simp⟩
      · simp only [typeSet, Finset.mem_filter, Finset.mem_univ, true_and] at hb_ts ⊢
        intro c
        rw [← hb_ts c]
        have heq : {i : Fin (n + k) // b (π i) = c} ≃ {i : Fin (n + k) // b i = c} :=
          { toFun := fun i => ⟨π i.1, i.2⟩
            invFun := fun i => ⟨π⁻¹ i.1, by simpa using i.2⟩
            left_inv := fun i => by apply Subtype.ext; simp
            right_inv := fun i => by apply Subtype.ext; simp }
        simpa [Fintype.card_subtype] using Fintype.card_congr heq
      · ext i
        simp only [Z, Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply]
        have h1 : b (π i) = z0 ↔ π i ∈ S₂ := by
          rw [← hbZ]; simp [Z]
        rw [h1, ← hπ_mem]
  let powAll : Finset (Finset (Fin (n + k))) := Finset.powersetCard m Finset.univ
  have hpowAll_ne : powAll.Nonempty := by
    have hcard : powAll.card = (n + k).choose m := by simp [powAll]
    exact Finset.card_pos.mp (hcard ▸ Nat.choose_pos hm_le)
  obtain ⟨S₀, hS₀⟩ := hpowAll_ne
  let c : ℕ := (fiber S₀).card
  have hS₀_card : S₀.card = m := (Finset.mem_powersetCard.mp hS₀).2
  have htotal : (typeSet lam).card = (n + k).choose m * c := by
    have hmaps : ∀ b ∈ typeSet lam, Z b ∈ powAll := by
      intro b hb
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hb).2 z0⟩
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    have hconst : ∀ S ∈ powAll, (fiber S).card = c := fun S hS =>
      hfiber_eq S S₀ (Finset.mem_powersetCard.mp hS).2 hS₀_card
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
    simp [powAll]
  let lastK : Finset (Fin (n + k)) := Finset.univ.image (Fin.natAdd n)
  let powGood : Finset (Finset (Fin (n + k))) := powAll.filter fun S => lastK ⊆ S
  have hgood : ((typeSet lam).filter fun b => ∀ j : Fin k, b (Fin.natAdd n j) = z0).card =
      powGood.card * c := by
    have hmaps : ∀ b ∈ ((typeSet lam).filter fun b => ∀ j : Fin k, b (Fin.natAdd n j) = z0),
        Z b ∈ powGood := by
      intro b hb
      rcases Finset.mem_filter.mp hb with ⟨hb_ts, hb_last⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, (Finset.mem_filter.mp hb_ts).2 z0⟩, ?_⟩
      intro t ht
      rcases Finset.mem_image.mp ht with ⟨j, _, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb_last j⟩
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    have hconst : ∀ S ∈ powGood,
        (((typeSet lam).filter fun b => ∀ j : Fin k, b (Fin.natAdd n j) = z0).filter fun b =>
          Z b = S).card = c := by
      intro S hS
      rcases Finset.mem_filter.mp hS with ⟨hS_all, hS_sub⟩
      have heq : ((typeSet lam).filter fun b => ∀ j : Fin k, b (Fin.natAdd n j) = z0).filter
          (fun b => Z b = S) = fiber S := by
        ext b
        simp only [fiber, Finset.mem_filter]
        constructor
        · rintro ⟨⟨hb1, _⟩, hb2⟩; exact ⟨hb1, hb2⟩
        · rintro ⟨hb1, hb2⟩
          refine ⟨⟨hb1, fun j => ?_⟩, hb2⟩
          have hmem : Fin.natAdd n j ∈ Z b := by
            rw [hb2]
            exact hS_sub (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩)
          exact (Finset.mem_filter.mp hmem).2
      rw [heq]
      exact hfiber_eq S S₀ (Finset.mem_powersetCard.mp hS_all).2 hS₀_card
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
  have hnatAdd_inj : Function.Injective (Fin.natAdd n : Fin k → Fin (n + k)) :=
    Fin.natAdd_injective k n
  have hcastAdd_inj : Function.Injective (Fin.castAdd k : Fin n → Fin (n + k)) :=
    Fin.castAdd_injective n k
  have hpowGood_card : powGood.card = n.choose (m - k) := by
    have hbij : powGood.card = (Finset.powersetCard (m - k) (Finset.univ : Finset (Fin n))).card := by
      refine Finset.card_bij (fun S _ => Finset.univ.filter fun i : Fin n => Fin.castAdd k i ∈ S)
        ?_ ?_ ?_
      · intro S hS
        rcases Finset.mem_filter.mp hS with ⟨hS_all, hS_sub⟩
        have hScard : S.card = m := (Finset.mem_powersetCard.mp hS_all).2
        refine Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩
        have hdisj : Disjoint (S.filter fun t => t ∈ lastK) (S.filter fun t => t ∉ lastK) :=
          Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
        have hunion : (S.filter fun t => t ∈ lastK) ∪ (S.filter fun t => t ∉ lastK) = S :=
          Finset.filter_union_filter_not_eq _ S
        have hpart1 : (S.filter fun t => t ∈ lastK) = lastK := by
          ext t; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hS_sub h, h⟩⟩
        have hlast_card : lastK.card = k := by
          rw [Finset.card_image_of_injective _ hnatAdd_inj]
          simp
        have hpart2 : (Finset.univ.filter fun i : Fin n => Fin.castAdd k i ∈ S).card =
            (S.filter fun t => t ∉ lastK).card := by
          refine Finset.card_bij (fun i _ => Fin.castAdd k i) ?_ ?_ ?_
          · intro i hi
            refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).2, ?_⟩
            intro hmem
            rcases Finset.mem_image.mp hmem with ⟨j, _, hj⟩
            have := congr_arg Fin.val hj
            simp at this
            omega
          · intro i₁ _ i₂ _ h
            exact hcastAdd_inj h
          · intro t ht
            rcases Finset.mem_filter.mp ht with ⟨htS, htnot⟩
            revert htS htnot
            refine Fin.addCases (fun i htS _ => ?_) (fun j _ htnot => ?_) t
            · exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, htS⟩, rfl⟩
            · exact absurd (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩) htnot
        have hsum := Finset.card_union_of_disjoint hdisj
        rw [hunion, hpart1, hlast_card, hScard] at hsum
        omega
      · intro S₁ hS₁ S₂ hS₂ heq
        have hsub1 := (Finset.mem_filter.mp hS₁).2
        have hsub2 := (Finset.mem_filter.mp hS₂).2
        ext t
        refine Fin.addCases (fun i => ?_) (fun j => ?_) t
        · have hi := Finset.ext_iff.mp heq i
          simpa using hi
        · have hm : Fin.natAdd n j ∈ lastK := Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩
          exact ⟨fun _ => hsub2 hm, fun _ => hsub1 hm⟩
      · intro A hA
        have hAcard : A.card = m - k := (Finset.mem_powersetCard.mp hA).2
        let S : Finset (Fin (n + k)) := A.image (Fin.castAdd k) ∪ lastK
        have hdisj : Disjoint (A.image (Fin.castAdd k)) lastK := by
          rw [Finset.disjoint_left]
          intro t ht1 ht2
          rcases Finset.mem_image.mp ht1 with ⟨i, _, rfl⟩
          rcases Finset.mem_image.mp ht2 with ⟨j, _, hj⟩
          have := congr_arg Fin.val hj
          simp at this
          omega
        refine ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩,
          Finset.subset_union_right⟩, ?_⟩
        · rw [Finset.card_union_of_disjoint hdisj,
            Finset.card_image_of_injective _ hcastAdd_inj,
            Finset.card_image_of_injective _ hnatAdd_inj, hAcard]
          simp only [Finset.card_univ, Fintype.card_fin]
          have hkm : k ≤ m := hlam0
          omega
        · ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro hiS
            rcases Finset.mem_union.mp hiS with h1 | h2
            · rcases Finset.mem_image.mp h1 with ⟨i', hi', h⟩
              rwa [hcastAdd_inj h] at hi'
            · rcases Finset.mem_image.mp h2 with ⟨j, _, hj⟩
              have := congr_arg Fin.val hj; simp at this; omega
          · intro hi
            exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, hi, rfl⟩)
    rw [hbij]
    simp
  have hc_pos : (0 : ℝ) < (c : ℝ) := by
    have hts_ne : (typeSet lam).Nonempty := by
      have hcard : Fintype.card (Fin (n + k)) = Fintype.card (Σ a : Fin d, Fin (lam.1 a)) := by
        simp [Fintype.card_sigma, lam.2]
      let e : Fin (n + k) ≃ Σ a : Fin d, Fin (lam.1 a) := Fintype.equivOfCardEq hcard
      refine ⟨fun i => (e i).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun a => ?_⟩⟩
      symm
      have hfin : lam.1 a = (Finset.univ : Finset (Fin (lam.1 a))).card := by simp
      rw [hfin]
      refine Finset.card_bij (fun (t : Fin (lam.1 a)) _ => e.symm ⟨a, t⟩) ?_ ?_ ?_
      · intro t _; simp
      · intro t₁ _ t₂ _ h; exact eq_of_heq (Sigma.mk.inj (e.symm.injective h)).2
      · intro i hi
        have hai : (e i).1 = a := (Finset.mem_filter.mp hi).2
        cases he : e i with
        | mk a' t =>
          have ha' : a' = a := by simpa [he] using hai
          subst ha'
          exact ⟨t, Finset.mem_univ t, by rw [← he, Equiv.symm_apply_apply]⟩
    have hpos_ts : 0 < (typeSet lam).card := Finset.card_pos.mpr hts_ne
    rw [htotal] at hpos_ts
    exact Nat.cast_pos.mpr (Nat.pos_of_mul_pos_left hpos_ts)
  rw [hgood, hpowGood_card, htotal]
  have hchoose_ne : (((n + k).choose m : ℝ)) ≠ 0 :=
    (Nat.cast_pos.mpr (Nat.choose_pos hm_le)).ne'
  push_cast
  change ((n.choose (m - k) : ℝ) * (c : ℝ)) / (((n + k).choose m : ℝ) * (c : ℝ)) =
    (n.choose (m - k) : ℝ) / ((n + k).choose m : ℝ)
  field_simp [hc_pos.ne', hchoose_ne]

private lemma trace_subspaceProj_mul {J : Type*} [Fintype J] [DecidableEq J] {K : Type*} [Fintype K]
    (S : Submodule ℂ (EuclideanSpace ℂ J)) (b : K → EuclideanSpace ℂ J)
    (hb_orth : Orthonormal ℂ b) (hb_span : Submodule.span ℂ (Set.range b) = S)
    (A : Matrix J J ℂ) :
    (subspaceProj S * A).trace = ∑ k : K, @inner ℂ _ _ (b k) (Matrix.toEuclideanLin A (b k)) := by
  classical
  let g := stdOrthonormalBasis ℂ Sᗮ
  have hcard_S : Module.finrank ℂ S = Fintype.card K := by
    rw [← hb_span, finrank_span_eq_card hb_orth.linearIndependent]
  have hcard_sum : Fintype.card K + Module.finrank ℂ Sᗮ = Fintype.card J := by
    have h := Submodule.finrank_add_finrank_orthogonal S
    rw [hcard_S, finrank_euclideanSpace] at h
    exact h
  let e_idx : K ⊕ Fin (Module.finrank ℂ Sᗮ) ≃ J :=
    Fintype.equivOfCardEq (by simp [hcard_sum])
  let f : J → EuclideanSpace ℂ J := fun j =>
    match e_idx.symm j with
    | Sum.inl k => b k
    | Sum.inr m => (g m : EuclideanSpace ℂ J)
  have hf : Orthonormal ℂ f := by
    rw [orthonormal_iff_ite]
    intro j₁ j₂
    dsimp only [f]
    cases h1 : e_idx.symm j₁ with
    | inl k₁ =>
      cases h2 : e_idx.symm j₂ with
      | inl k₂ =>
        rw [orthonormal_iff_ite.mp hb_orth]
        have hiff : k₁ = k₂ ↔ j₁ = j₂ := by
          constructor
          · intro h; subst h; exact e_idx.symm.injective (h1.trans h2.symm)
          · intro h; subst h; have := h1.symm.trans h2; exact Sum.inl.inj this
        by_cases hk : k₁ = k₂
        · simp [hk, hiff.mp hk]
        · simp [hk, mt hiff.mpr hk]
      | inr m₂ =>
        have hne : j₁ ≠ j₂ := by intro h; subst h; rw [h1] at h2; cases h2
        rw [if_neg hne]
        have hbS : b k₁ ∈ S := hb_span ▸ Submodule.subset_span ⟨k₁, rfl⟩
        exact Submodule.inner_right_of_mem_orthogonal hbS (g m₂).2
    | inr m₁ =>
      cases h2 : e_idx.symm j₂ with
      | inl k₂ =>
        have hne : j₁ ≠ j₂ := by intro h; subst h; rw [h1] at h2; cases h2
        rw [if_neg hne]
        have hbS : b k₂ ∈ S := hb_span ▸ Submodule.subset_span ⟨k₂, rfl⟩
        exact Submodule.inner_left_of_mem_orthogonal hbS (g m₁).2
      | inr m₂ =>
        change @inner ℂ _ _ (g m₁) (g m₂) = _
        rw [orthonormal_iff_ite.mp g.orthonormal]
        have hiff : m₁ = m₂ ↔ j₁ = j₂ := by
          constructor
          · intro h; subst h; exact e_idx.symm.injective (h1.trans h2.symm)
          · intro h; subst h; have := h1.symm.trans h2; exact Sum.inr.inj this
        by_cases hm : m₁ = m₂
        · simp [hm, hiff.mp hm]
        · simp [hm, mt hiff.mpr hm]
  let F : Matrix J J ℂ := Matrix.of fun x j => (f j).ofLp x
  have hF1 : Fᴴ * F = 1 := by
    ext j₁ j₂
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hinner : ∑ x : J, Fᴴ j₁ x * F x j₂ = @inner ℂ _ _ (f j₁) (f j₂) := by
      simp only [Matrix.conjTranspose_apply, F, Matrix.of_apply,
        EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply]
      exact Finset.sum_congr rfl fun x _ => mul_comm _ _
    rw [hinner, orthonormal_iff_ite.mp hf]
  have hF2 : F * Fᴴ = 1 := mul_eq_one_comm.mp hF1
  have htr : (subspaceProj S * A).trace =
      ∑ j : J, @inner ℂ _ _ (f j) (Matrix.toEuclideanLin (subspaceProj S * A) (f j)) := by
    let M : Matrix J J ℂ := subspaceProj S * A
    change M.trace = ∑ j : J, @inner ℂ _ _ (f j) (Matrix.toEuclideanLin M (f j))
    have h1 : M.trace = (Fᴴ * M * F).trace := by
      rw [Matrix.trace_mul_cycle, hF2, Matrix.one_mul]
    rw [h1, Matrix.trace]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.diag_apply, Matrix.mul_apply]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, F, Matrix.of_apply,
      EuclideanSpace.inner_eq_star_dotProduct, Matrix.toLpLin_apply, Matrix.mulVec,
      dotProduct, Pi.star_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  rw [htr]
  refine (Equiv.sum_comp e_idx _).symm.trans ?_
  rw [Fintype.sum_sum_type]
  have hleft : ∀ k : K,
      @inner ℂ _ _ (f (e_idx (Sum.inl k)))
        (Matrix.toEuclideanLin (subspaceProj S * A) (f (e_idx (Sum.inl k)))) =
      @inner ℂ _ _ (b k) (Matrix.toEuclideanLin A (b k)) := by
    intro k
    have hfk : f (e_idx (Sum.inl k)) = b k := by simp [f]
    rw [hfk, toEuclideanLin_mul_apply]
    conv_lhs => rw [← (subspaceProj_isHermitian S).eq]
    rw [← inner_toEuclideanLin_conjTranspose, toEuclideanLin_subspaceProj]
    have hbS : b k ∈ S := hb_span ▸ Submodule.subset_span ⟨k, rfl⟩
    rw [Submodule.starProjection_eq_self_iff.mpr hbS]
  have hright : ∀ m : Fin (Module.finrank ℂ Sᗮ),
      @inner ℂ _ _ (f (e_idx (Sum.inr m)))
        (Matrix.toEuclideanLin (subspaceProj S * A) (f (e_idx (Sum.inr m)))) = 0 := by
    intro m
    have hfm : f (e_idx (Sum.inr m)) = (g m : EuclideanSpace ℂ J) := by simp [f]
    rw [hfm, toEuclideanLin_mul_apply]
    conv_lhs => rw [← (subspaceProj_isHermitian S).eq]
    rw [← inner_toEuclideanLin_conjTranspose, toEuclideanLin_subspaceProj,
      starProjection_eq_zero_of_mem_orth S (g m).2, inner_zero_left]
  simp_rw [hleft, hright]
  simp

theorem solution {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    (n k r : ℕ) (hk : 2 ≤ k) (hr : r < n) (ν₀ : RankOneProj I) :
    let P₀ : Matrix (Fin n → I) (Fin n → I) ℂ :=
      Matrix.toEuclideanLin.symm
        ((iidSpan ν₀.1 n (n - r)).starProjection : EuclideanSpace ℂ (Fin n → I) →ₗ[ℂ] _)
    let A₀ : Matrix (Fin (n + k) → I) (Fin (n + k) → I) ℂ :=
      fun x y =>
        (1 - P₀) (fun i => x (Fin.castAdd k i)) (fun i => y (Fin.castAdd k i)) *
          tensorPow ν₀.1 k (fun j => x (Fin.natAdd n j)) (fun j => y (Fin.natAdd n j))
    (Module.finrank ℂ (symSubspace I k) : ℝ) * ((symProj I (n + k) * A₀).trace).re /
      (Module.finrank ℂ (symSubspace I (n + k)) : ℝ) ≤
      Real.exp (-((k : ℝ) * ((r : ℝ) + 1)) / ((n : ℝ) + (k : ℝ)) +
        (Fintype.card I : ℝ) * Real.log (k : ℝ)) := by
  classical
  intro P₀ A₀
  let d := Fintype.card I
  have hd_pos : 0 < d := Fintype.card_pos
  let z0 : Fin d := ⟨0, hd_pos⟩
  obtain ⟨φ₀, hφ₀_norm, hφ₀⟩ := rankOneProj_exists_unit_vec ν₀
  have hφ₀_ne : φ₀ ≠ 0 := by intro h; rw [h, norm_zero] at hφ₀_norm; exact zero_ne_one hφ₀_norm
  -- Extend φ₀ to an orthonormal basis ω : OrthonormalBasis (Fin d) ℂ (EuclideanSpace ℂ I) with ω 0 = φ₀.
  let W : Submodule ℂ (EuclideanSpace ℂ I) := Submodule.span ℂ {φ₀}
  let g := stdOrthonormalBasis ℂ Wᗮ
  have hcard_W : Module.finrank ℂ W = 1 := finrank_span_singleton hφ₀_ne
  have hcard_orth : Fintype.card {c : Fin d // c ≠ z0} = Module.finrank ℂ Wᗮ := by
    have h1 := Submodule.finrank_add_finrank_orthogonal W
    rw [hcard_W, finrank_euclideanSpace] at h1
    have h2 : Fintype.card {c : Fin d // c ≠ z0} + 1 = d := by
      have hcompl : Fintype.card {c : Fin d // c ≠ z0} = d - 1 := by
        have hc := Fintype.card_subtype_compl (fun c : Fin d => c = z0)
        have hsub : Fintype.card {c : Fin d // c = z0} = 1 := Fintype.card_unique
        simpa [Fintype.card_fin, hsub] using hc
      omega
    omega
  let e_c : {c : Fin d // c ≠ z0} ≃ Fin (Module.finrank ℂ Wᗮ) := Fintype.equivFinOfCardEq hcard_orth
  let ω_fun : Fin d → EuclideanSpace ℂ I := fun c =>
    if h : c = z0 then φ₀ else (g (e_c ⟨c, h⟩) : EuclideanSpace ℂ I)
  have hω_orth : Orthonormal ℂ ω_fun := by
    rw [orthonormal_iff_ite]
    intro c₁ c₂
    by_cases h1 : c₁ = z0 <;> by_cases h2 : c₂ = z0
    · subst h1; subst h2
      simp [ω_fun, inner_self_eq_norm_sq_to_K, hφ₀_norm]
    · subst h1
      simp only [ω_fun, dif_pos rfl, dif_neg h2, if_neg (Ne.symm h2)]
      exact Submodule.inner_right_of_mem_orthogonal (Submodule.subset_span (Set.mem_singleton φ₀))
        (g (e_c ⟨c₂, h2⟩)).2
    · subst h2
      simp only [ω_fun, dif_neg h1, dif_pos rfl, if_neg h1]
      exact Submodule.inner_left_of_mem_orthogonal (Submodule.subset_span (Set.mem_singleton φ₀))
        (g (e_c ⟨c₁, h1⟩)).2
    · simp only [ω_fun, dif_neg h1, dif_neg h2]
      change @inner ℂ _ _ (g (e_c ⟨c₁, h1⟩)) (g (e_c ⟨c₂, h2⟩)) = _
      rw [orthonormal_iff_ite.mp g.orthonormal]
      by_cases h12 : c₁ = c₂
      · subst h12; simp
      · have : e_c ⟨c₁, h1⟩ ≠ e_c ⟨c₂, h2⟩ := fun h =>
          h12 (congr_arg Subtype.val (e_c.injective h))
        simp [h12, this]
  have hcard_fin : Fintype.card (Fin d) = Module.finrank ℂ (EuclideanSpace ℂ I) := by
    simp [d, finrank_euclideanSpace]
  haveI : Nonempty (Fin d) := ⟨z0⟩
  let ω : OrthonormalBasis (Fin d) ℂ (EuclideanSpace ℂ I) :=
    (basisOfLinearIndependentOfCardEqFinrank hω_orth.linearIndependent hcard_fin).toOrthonormalBasis
      (by simpa [coe_basisOfLinearIndependentOfCardEqFinrank] using hω_orth)
  have hω0 : ω z0 = φ₀ := by
    simp [ω, ω_fun]
  have hA₀_tb : A₀ = tensorBlock (1 - P₀) (tensorPow ν₀.1 k) := rfl
  have hP₀_eq : P₀ = subspaceProj (iidSpan ν₀.1 n (n - r)) := rfl
  have hlem5_nk := lemma_5 ω (n + k)
  have hlem5_k := lemma_5 ω k
  let c_k : ℝ := (Module.finrank ℂ (symSubspace I k) : ℝ)
  let c_nk : ℝ := (Module.finrank ℂ (symSubspace I (n + k)) : ℝ)
  have hck_pos : 0 < c_k := by
    have h1 : c_k = ((k + Fintype.card I - 1).choose k : ℝ) := by
      simp only [c_k, hlem5_k.2.2.1, hlem5_k.2.2.2]
    rw [h1]
    exact Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hcnk_pos : 0 < c_nk := by
    have h1 : c_nk = ((n + k + Fintype.card I - 1).choose (n + k) : ℝ) := by
      simp only [c_nk, hlem5_nk.2.2.1, hlem5_nk.2.2.2]
    rw [h1]
    exact Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have ht_sum : (symProj I (n + k) * A₀).trace =
      ∑ lam : TypeClass d (n + k),
        @inner ℂ _ _ (typeVector (n := n + k) ⇑ω lam)
          (Matrix.toEuclideanLin A₀ (typeVector (n := n + k) ⇑ω lam)) :=
    trace_subspaceProj_mul (symSubspace I (n + k)) (typeVector (n := n + k) ⇑ω)
      hlem5_nk.1 hlem5_nk.2.1 A₀
  have hterm_le : ∀ lam : TypeClass d (n + k),
      (@inner ℂ _ _ (typeVector (n := n + k) ⇑ω lam)
        (Matrix.toEuclideanLin A₀ (typeVector (n := n + k) ⇑ω lam))).re ≤
      Real.exp (-((k : ℝ) * ((r : ℝ) + 1)) / ((n : ℝ) + (k : ℝ))) := by
    intro lam
    let Φ := typeVector (n := n + k) ⇑ω lam
    let B : Finset (Fin (n + k) → Fin d) := typeSet lam
    let Bgood : Finset (Fin (n + k) → Fin d) :=
      B.filter fun b => ∀ j : Fin k, b (Fin.natAdd n j) = z0
    let prodV (m : ℕ) (b : Fin m → Fin d) : EuclideanSpace ℂ (Fin m → I) :=
      WithLp.toLp 2 fun x => ∏ i : Fin m, (ω (b i)).ofLp (x i)
    have hproj_k_prod : ∀ b : Fin (n + k) → Fin d,
        Matrix.toEuclideanLin (tensorBlock (1 : Matrix (Fin n → I) (Fin n → I) ℂ) (tensorPow ν₀.1 k))
          (prodV (n + k) b) =
        if ∀ j : Fin k, b (Fin.natAdd n j) = z0 then prodV (n + k) b else 0 := by
      intro b
      apply WithLp.ofLp_injective 2
      ext x
      simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, tensorBlock, Matrix.one_apply,
        prodV, hφ₀, ← hω0, tensorPow_vecMulVec, Matrix.vecMulVec_apply, Pi.star_apply]
      refine (Equiv.sum_comp (splitEquiv I n k).symm _).symm.trans ?_
      rw [Fintype.sum_prod_type]
      simp only [splitEquiv, Equiv.coe_fn_symm_mk, Fin.append_left, Fin.append_right,
        Fin.prod_univ_add]
      rw [Finset.sum_eq_single (fun i => x (Fin.castAdd k i))]
      · simp only [↓reduceIte, one_mul]
        have hfac : ∑ z : Fin k → I,
            ((∏ j : Fin k, (ω z0).ofLp (x (Fin.natAdd n j))) *
              star (∏ j : Fin k, (ω z0).ofLp (z j))) *
            ((∏ i : Fin n, (ω (b (Fin.castAdd k i))).ofLp (x (Fin.castAdd k i))) *
              (∏ j : Fin k, (ω (b (Fin.natAdd n j))).ofLp (z j))) =
            (∏ i : Fin n, (ω (b (Fin.castAdd k i))).ofLp (x (Fin.castAdd k i))) *
            (∏ j : Fin k, (ω z0).ofLp (x (Fin.natAdd n j))) *
            (∑ z : Fin k → I, ∏ j : Fin k,
              star ((ω z0).ofLp (z j)) * (ω (b (Fin.natAdd n j))).ofLp (z j)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun z _ => ?_
          simp only [star_prod, Finset.prod_mul_distrib]
          ring
        rw [hfac, ← Fintype.prod_sum (fun (j : Fin k) (y : I) =>
          star ((ω z0).ofLp y) * (ω (b (Fin.natAdd n j))).ofLp y)]
        have hinner_j : ∀ j : Fin k,
            ∑ y : I, star ((ω z0).ofLp y) * (ω (b (Fin.natAdd n j))).ofLp y =
            if b (Fin.natAdd n j) = z0 then 1 else 0 := by
          intro j
          have hi : ∑ y : I, star ((ω z0).ofLp y) * (ω (b (Fin.natAdd n j))).ofLp y =
              @inner ℂ _ _ (ω z0) (ω (b (Fin.natAdd n j))) := by
            simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply]
            exact Finset.sum_congr rfl fun y _ => mul_comm _ _
          rw [hi, orthonormal_iff_ite.mp ω.orthonormal]
          by_cases h : b (Fin.natAdd n j) = z0
          · simp [h]
          · simp [h, Ne.symm h]
        simp_rw [hinner_j]
        by_cases hall : ∀ j : Fin k, b (Fin.natAdd n j) = z0
        · simp [hall, Fin.prod_univ_add]
        · rw [if_neg hall]
          push Not at hall
          obtain ⟨j₀, hj₀⟩ := hall
          have h0 : ∏ j : Fin k, (if b (Fin.natAdd n j) = z0 then (1 : ℂ) else 0) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ j₀) (if_neg hj₀)
          rw [h0, mul_zero]
          simp
      · intro u _ hu; simp [Ne.symm hu]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hΦ_eq : Φ = ((Real.sqrt (1 / (B.card : ℝ)) : ℝ) : ℂ) • ∑ b ∈ B, prodV (n + k) b := by
      apply WithLp.ofLp_injective 2
      ext x
      simp [Φ, B, typeVector, prodV, Finset.sum_apply]
    have hproj_k_Φ : Matrix.toEuclideanLin
        (tensorBlock (1 : Matrix (Fin n → I) (Fin n → I) ℂ) (tensorPow ν₀.1 k)) Φ =
        ((Real.sqrt (1 / (B.card : ℝ)) : ℝ) : ℂ) • ∑ b ∈ Bgood, prodV (n + k) b := by
      rw [hΦ_eq, map_smul, map_sum]
      congr 1
      simp_rw [hproj_k_prod]
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
    by_cases hlt_k : lam.1 z0 < k
    · have hBgood0 : Bgood = ∅ := by
        ext b
        simp only [Bgood, B, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro hb hall
        have hle : k ≤ (Finset.univ.filter fun i : Fin (n + k) => b i = z0).card := by
          have hsub : (Finset.univ.image (Fin.natAdd n)) ⊆
              (Finset.univ.filter fun i : Fin (n + k) => b i = z0) := by
            intro t ht
            rcases Finset.mem_image.mp ht with ⟨j, _, rfl⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall j⟩
          have hc := Finset.card_le_card hsub
          rw [Finset.card_image_of_injective _ (Fin.natAdd_injective k n)] at hc
          simpa using hc
        have hcard := (Finset.mem_filter.mp hb).2 z0
        omega
      have hA₀_Φ : Matrix.toEuclideanLin A₀ Φ = 0 := by
        have hfac : A₀ = tensorBlock (1 - P₀) 1 *
            tensorBlock 1 (tensorPow ν₀.1 k) := by
          rw [hA₀_tb, ← tensorBlock_mul, Matrix.mul_one, Matrix.one_mul]
        rw [hfac, toEuclideanLin_mul_apply, hproj_k_Φ, hBgood0, Finset.sum_empty, smul_zero,
          map_zero]
      rw [hA₀_Φ, inner_zero_right, Complex.zero_re]
      exact (Real.exp_pos _).le
    · have hge_k : k ≤ lam.1 z0 := not_lt.mp hlt_k
      by_cases hge_nr : n - r + k ≤ lam.1 z0
      · have hkill : ∀ b ∈ Bgood,
            Matrix.toEuclideanLin (tensorBlock (1 - P₀) 1) (prodV (n + k) b) = 0 := by
          intro b hb
          rcases Finset.mem_filter.mp hb with ⟨hb_B, hb_last⟩
          let b1 : Fin n → Fin d := fun i => b (Fin.castAdd k i)
          have hb1_zeros : n - r ≤ (Finset.univ.filter fun i : Fin n => b1 i = z0).card := by
            have htot := (Finset.mem_filter.mp hb_B).2 z0
            have hpart : (Finset.univ.filter fun t : Fin (n + k) => b t = z0).card =
                (Finset.univ.filter fun i : Fin n => b1 i = z0).card +
                (Finset.univ.filter fun j : Fin k => b (Fin.natAdd n j) = z0).card := by
              rw [Finset.card_filter, Finset.card_filter, Finset.card_filter, Fin.sum_univ_add]
            have hlast_k : (Finset.univ.filter fun j : Fin k => b (Fin.natAdd n j) = z0).card = k := by
              have : (Finset.univ.filter fun j : Fin k => b (Fin.natAdd n j) = z0) = Finset.univ := by
                ext j; simp [hb_last j]
              rw [this]; simp
            omega
          have hb1_iid : prodV n b1 ∈ iidSpan ν₀.1 n (n - r) := by
            obtain ⟨S1, hS1_sub, hS1_card⟩ := Finset.exists_subset_card_eq hb1_zeros
            let Front : Finset (Fin n) := Finset.univ.filter fun i : Fin n => (i : ℕ) < n - r
            have hFront_card : Front.card = n - r := by
              have hbij : Front.card = (Finset.univ : Finset (Fin (n - r))).card := by
                refine Finset.card_bij (fun i hi => ⟨i.1, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_
                · intro _ _; exact Finset.mem_univ _
                · intro i₁ _ i₂ _ h; exact Fin.ext (by simpa using congr_arg Fin.val h)
                · intro j _
                  exact ⟨⟨j.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, rfl⟩
              simpa using hbij
            have hcard_in : Fintype.card {i : Fin n // i ∈ Front} = Fintype.card {i : Fin n // i ∈ S1} := by
              simp [Fintype.card_subtype, hFront_card, hS1_card]
            have hcard_out : Fintype.card {i : Fin n // i ∉ Front} = Fintype.card {i : Fin n // i ∉ S1} := by
              have hc1 : Frontᶜ.card = n - (n - r) := by
                have := Finset.card_add_card_compl Front
                simp only [Fintype.card_fin, hFront_card] at this
                omega
              have hc2 : S1ᶜ.card = n - (n - r) := by
                have := Finset.card_add_card_compl S1
                simp only [Fintype.card_fin, hS1_card] at this
                omega
              have h1 : Fintype.card {i : Fin n // i ∉ Front} = Frontᶜ.card := by
                rw [Fintype.card_subtype]; congr 1; ext i; simp
              have h2 : Fintype.card {i : Fin n // i ∉ S1} = S1ᶜ.card := by
                rw [Fintype.card_subtype]; congr 1; ext i; simp
              rw [h1, h2, hc1, hc2]
            let e_in := Fintype.equivOfCardEq hcard_in
            let e_out := Fintype.equivOfCardEq hcard_out
            let π : Equiv.Perm (Fin n) :=
              { toFun := fun i => if h : i ∈ Front then (e_in ⟨i, h⟩).1 else (e_out ⟨i, h⟩).1
                invFun := fun j => if h : j ∈ S1 then (e_in.symm ⟨j, h⟩).1 else (e_out.symm ⟨j, h⟩).1
                left_inv := fun i => by
                  by_cases h : i ∈ Front
                  · simp [h, (e_in ⟨i, h⟩).2]
                  · simp [h, (e_out ⟨i, h⟩).2]
                right_inv := fun j => by
                  by_cases h : j ∈ S1
                  · simp [h, (e_in.symm ⟨j, h⟩).2]
                  · simp [h, (e_out.symm ⟨j, h⟩).2] }
            apply Submodule.subset_span
            refine ⟨π⁻¹, ?_⟩
            have hperm_prod : permLin π⁻¹ (prodV n b1) = prodV n (b1 ∘ ⇑π) := by
              apply WithLp.ofLp_injective 2
              ext x
              simp only [permLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, permMatrix,
                prodV, Function.comp_apply]
              simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
                Function.comp_apply]
              have hcomp := Equiv.prod_comp π (fun i => (ω (b1 i)).ofLp (x (π⁻¹ i)))
              rw [← hcomp]
              refine Finset.prod_congr rfl fun i _ => by simp
            rw [hperm_prod]
            apply WithLp.ofLp_injective 2
            ext x
            simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, iidOp, prodV,
              Function.comp_apply]
            have hsum : ∑ y : Fin n → I,
                (∏ i : Fin n, if (i : ℕ) < n - r then ν₀.1 (x i) (y i) else if x i = y i then 1 else 0) *
                (∏ i : Fin n, (ω (b1 (π i))).ofLp (y i)) =
                ∑ y : Fin n → I, ∏ i : Fin n,
                  (if (i : ℕ) < n - r then ν₀.1 (x i) (y i) else if x i = y i then 1 else 0) *
                  (ω (b1 (π i))).ofLp (y i) :=
              Finset.sum_congr rfl fun y _ => (Finset.prod_mul_distrib).symm
            rw [hsum, ← Fintype.prod_sum (fun (i : Fin n) (y : I) =>
              (if (i : ℕ) < n - r then ν₀.1 (x i) (y) else if x i = y then 1 else 0) *
                (ω (b1 (π i))).ofLp y)]
            refine Finset.prod_congr rfl fun i _ => ?_
            by_cases hi : (i : ℕ) < n - r
            · simp only [if_pos hi]
              have hiF : i ∈ Front := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
              have hπi : π i ∈ S1 := by simp [π, hiF, (e_in ⟨i, hiF⟩).2]
              have hbπi : b1 (π i) = z0 := (Finset.mem_filter.mp (hS1_sub hπi)).2
              rw [hbπi, hφ₀, ← hω0]
              simp only [Matrix.vecMulVec_apply, Pi.star_apply]
              have hfac : ∑ y : I, (ω z0).ofLp (x i) * star ((ω z0).ofLp y) * (ω z0).ofLp y =
                  (ω z0).ofLp (x i) * ∑ y : I, star ((ω z0).ofLp y) * (ω z0).ofLp y := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => by ring
              rw [hfac]
              have h1 : ∑ y : I, star ((ω z0).ofLp y) * (ω z0).ofLp y = 1 := by
                have h := orthonormal_iff_ite.mp ω.orthonormal z0 z0
                have hi' : ∑ y : I, star ((ω z0).ofLp y) * (ω z0).ofLp y = @inner ℂ _ _ (ω z0) (ω z0) := by
                  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply]
                  exact Finset.sum_congr rfl fun y _ => mul_comm _ _
                rw [hi', h]; simp
              rw [h1, mul_one]
            · simp [hi]
          have h1P_b1 : Matrix.toEuclideanLin (1 - P₀) (prodV n b1) = 0 := by
            rw [map_sub, LinearMap.sub_apply, hP₀_eq, toEuclideanLin_subspaceProj,
              Submodule.starProjection_eq_self_iff.mpr hb1_iid]
            have h1id : Matrix.toEuclideanLin (1 : Matrix (Fin n → I) (Fin n → I) ℂ) (prodV n b1) =
                prodV n b1 := by
              apply WithLp.ofLp_injective 2; simp [Matrix.toLpLin_apply]
            rw [h1id, sub_self]
          apply WithLp.ofLp_injective 2
          ext x
          simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, tensorBlock,
            Matrix.one_apply, prodV, WithLp.ofLp_zero, Pi.zero_apply]
          refine (Equiv.sum_comp (splitEquiv I n k).symm _).symm.trans ?_
          rw [Fintype.sum_prod_type]
          simp only [splitEquiv, Equiv.coe_fn_symm_mk, Fin.append_left, Fin.append_right,
            Fin.prod_univ_add]
          rw [Finset.sum_comm]
          rw [Finset.sum_eq_single (fun j => x (Fin.natAdd n j))]
          · simp only [↓reduceIte, mul_one]
            have hfac : ∑ u : Fin n → I,
                (1 - P₀) (fun i => x (Fin.castAdd k i)) u *
                ((∏ i : Fin n, (ω (b (Fin.castAdd k i))).ofLp (u i)) *
                  (∏ j : Fin k, (ω (b (Fin.natAdd n j))).ofLp (x (Fin.natAdd n j)))) =
                ((1 - P₀) *ᵥ (prodV n b1).ofLp) (fun i => x (Fin.castAdd k i)) *
                (∏ j : Fin k, (ω (b (Fin.natAdd n j))).ofLp (x (Fin.natAdd n j))) := by
              simp only [Matrix.mulVec, dotProduct, prodV, b1, Finset.sum_mul]
              refine Finset.sum_congr rfl fun u _ => by ring
            rw [hfac]
            have h0 := congr_arg (fun v : EuclideanSpace ℂ (Fin n → I) =>
              v.ofLp (fun i => x (Fin.castAdd k i))) h1P_b1
            simp only [Matrix.toLpLin_apply, WithLp.ofLp_zero, Pi.zero_apply] at h0
            rw [h0, zero_mul]
          · intro v _ hv; simp [Ne.symm hv]
          · intro h; exact absurd (Finset.mem_univ _) h
        have hA₀_Φ : Matrix.toEuclideanLin A₀ Φ = 0 := by
          have hfac : A₀ = tensorBlock (1 - P₀) 1 *
              tensorBlock 1 (tensorPow ν₀.1 k) := by
            rw [hA₀_tb, ← tensorBlock_mul, Matrix.mul_one, Matrix.one_mul]
          rw [hfac, toEuclideanLin_mul_apply, hproj_k_Φ, map_smul, map_sum,
            Finset.sum_eq_zero hkill, smul_zero]
        rw [hA₀_Φ, inner_zero_right, Complex.zero_re]
        exact (Real.exp_pos _).le
      · have hlt_nr : lam.1 z0 < n - r + k := not_le.mp hge_nr
        let v_k : EuclideanSpace ℂ (Fin (n + k) → I) :=
          Matrix.toEuclideanLin (tensorBlock (1 : Matrix (Fin n → I) (Fin n → I) ℂ) (tensorPow ν₀.1 k)) Φ
        have hle_norm : (@inner ℂ _ _ Φ (Matrix.toEuclideanLin A₀ Φ)).re ≤ ‖v_k‖ ^ 2 := by
          have hA₀_split : A₀ = tensorBlock 1 (tensorPow ν₀.1 k) *
              tensorBlock (1 - P₀) 1 * tensorBlock 1 (tensorPow ν₀.1 k) := by
            rw [hA₀_tb, ← tensorBlock_mul, ← tensorBlock_mul, Matrix.one_mul, Matrix.mul_one,
              Matrix.mul_one, ← tensorPow_mul, ν₀.2.2.1]
          have hBk_herm : (tensorBlock (1 : Matrix (Fin n → I) (Fin n → I) ℂ) (tensorPow ν₀.1 k))ᴴ =
              tensorBlock 1 (tensorPow ν₀.1 k) := by
            rw [tensorBlock_conjTranspose, Matrix.conjTranspose_one, tensorPow_conjTranspose,
              ν₀.2.1.eq]
          have hP_psd : (tensorBlock P₀ (1 : Matrix (Fin k → I) (Fin k → I) ℂ)).PosSemidef := by
            have hP_h : (tensorBlock P₀ (1 : Matrix (Fin k → I) (Fin k → I) ℂ))ᴴ =
                tensorBlock P₀ 1 := by
              rw [tensorBlock_conjTranspose, Matrix.conjTranspose_one, hP₀_eq,
                (subspaceProj_isHermitian _).eq]
            have hP_id : tensorBlock P₀ (1 : Matrix (Fin k → I) (Fin k → I) ℂ) *
                tensorBlock P₀ 1 = tensorBlock P₀ 1 := by
              rw [← tensorBlock_mul, Matrix.mul_one, hP₀_eq, subspaceProj_idem]
            have h : tensorBlock P₀ (1 : Matrix (Fin k → I) (Fin k → I) ℂ) =
                (tensorBlock P₀ 1)ᴴ * tensorBlock P₀ 1 := by
              rw [hP_h, hP_id]
            rw [h]; exact Matrix.posSemidef_conjTranspose_mul_self _
          have hsum1 : tensorBlock (1 - P₀) (1 : Matrix (Fin k → I) (Fin k → I) ℂ) +
              tensorBlock P₀ 1 = 1 := by
            rw [← tensorBlock_one_one]
            ext a b
            simp [tensorBlock, sub_mul]
          have hinner_eq : @inner ℂ _ _ Φ (Matrix.toEuclideanLin A₀ Φ) =
              @inner ℂ _ _ v_k (Matrix.toEuclideanLin (tensorBlock (1 - P₀) 1) v_k) := by
            rw [hA₀_split, toEuclideanLin_mul_apply, toEuclideanLin_mul_apply]
            have h := inner_toEuclideanLin_conjTranspose
              (tensorBlock (1 : Matrix (Fin n → I) (Fin n → I) ℂ) (tensorPow ν₀.1 k))
              Φ (Matrix.toEuclideanLin (tensorBlock (1 - P₀) 1) v_k)
            rw [hBk_herm] at h
            exact h.symm
          have hdiff_nonneg : 0 ≤ (@inner ℂ _ _ v_k
              (Matrix.toEuclideanLin (tensorBlock P₀ 1) v_k)).re := by
            have h := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hP_psd).2 v_k.ofLp
            have hi : @inner ℂ _ _ v_k (Matrix.toEuclideanLin (tensorBlock P₀ 1) v_k) =
                star v_k.ofLp ⬝ᵥ tensorBlock P₀ 1 *ᵥ v_k.ofLp := by
              simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Matrix.toLpLin_apply,
                Pi.star_apply]
              exact Finset.sum_congr rfl fun a _ => mul_comm _ _
            rw [hi]
            exact (Complex.le_def.mp h).1
          have hadd : (@inner ℂ _ _ v_k (Matrix.toEuclideanLin (tensorBlock (1 - P₀) 1) v_k)).re +
              (@inner ℂ _ _ v_k (Matrix.toEuclideanLin (tensorBlock P₀ 1) v_k)).re =
              ‖v_k‖ ^ 2 := by
            have h1id : Matrix.toEuclideanLin (1 : Matrix (Fin (n + k) → I) (Fin (n + k) → I) ℂ) v_k = v_k := by
              apply WithLp.ofLp_injective 2; simp [Matrix.toLpLin_apply]
            rw [← Complex.add_re, ← inner_add_right, ← LinearMap.add_apply,
              ← map_add, hsum1, h1id, euclid_norm_sq_eq_re_inner]
          rw [hinner_eq]
          linarith
        have hnorm_vk : ‖v_k‖ ^ 2 = (Bgood.card : ℝ) / (B.card : ℝ) := by
          rw [euclid_norm_sq_eq_re_inner]
          change (@inner ℂ _ _ (Matrix.toEuclideanLin (tensorBlock 1 (tensorPow ν₀.1 k)) Φ)
            (Matrix.toEuclideanLin (tensorBlock 1 (tensorPow ν₀.1 k)) Φ)).re = _
          rw [hproj_k_Φ, inner_smul_left, inner_smul_right, sum_inner]
          simp only [inner_sum, Complex.conj_ofReal]
          have hprod_orth : ∀ b₁ b₂ : Fin (n + k) → Fin d,
              @inner ℂ _ _ (prodV (n + k) b₁) (prodV (n + k) b₂) = if b₁ = b₂ then 1 else 0 := by
            intro b₁ b₂
            have h1 : @inner ℂ _ _ (prodV (n + k) b₁) (prodV (n + k) b₂) =
                ∑ x : Fin (n + k) → I, ∏ i, star ((ω (b₁ i)).ofLp (x i)) * (ω (b₂ i)).ofLp (x i) := by
              simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, prodV,
                Pi.star_apply, star_prod]
              refine Finset.sum_congr rfl fun x _ => ?_
              rw [← Finset.prod_mul_distrib]
              exact Finset.prod_congr rfl fun i _ => mul_comm _ _
            rw [h1, ← Fintype.prod_sum (fun (i : Fin (n + k)) (y : I) =>
              star ((ω (b₁ i)).ofLp y) * (ω (b₂ i)).ofLp y)]
            have h2 : ∀ i, ∑ y : I, star ((ω (b₁ i)).ofLp y) * (ω (b₂ i)).ofLp y =
                if b₁ i = b₂ i then 1 else 0 := by
              intro i
              have hi : ∑ y : I, star ((ω (b₁ i)).ofLp y) * (ω (b₂ i)).ofLp y =
                  @inner ℂ _ _ (ω (b₁ i)) (ω (b₂ i)) := by
                simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply]
                exact Finset.sum_congr rfl fun y _ => mul_comm _ _
              rw [hi, orthonormal_iff_ite.mp ω.orthonormal]
            simp_rw [h2]
            by_cases h : b₁ = b₂
            · subst h; simp
            · rw [if_neg h]
              have hex : ∃ i, b₁ i ≠ b₂ i := by
                by_contra hall; push Not at hall; exact h (funext hall)
              obtain ⟨i₀, hi₀⟩ := hex
              exact Finset.prod_eq_zero (Finset.mem_univ i₀) (if_neg hi₀)
          simp_rw [hprod_orth]
          have hsum_card : ∑ b₁ ∈ Bgood, ∑ b₂ ∈ Bgood, (if b₁ = b₂ then (1 : ℂ) else 0) =
              (Bgood.card : ℂ) := by
            simp [Finset.sum_ite_eq]
          have hsq_r : Real.sqrt (1 / (B.card : ℝ)) * Real.sqrt (1 / (B.card : ℝ)) = 1 / (B.card : ℝ) :=
            Real.mul_self_sqrt (by positivity)
          rw [hsum_card, ← mul_assoc, ← Complex.ofReal_mul, hsq_r]
          have hmul_c : ((1 / (B.card : ℝ) : ℝ) : ℂ) * (Bgood.card : ℂ) =
              (((1 / (B.card : ℝ)) * (Bgood.card : ℝ) : ℝ) : ℂ) := by push_cast; rfl
          rw [hmul_c, Complex.ofReal_re]
          ring
        have hratio := card_typeSet_last_zero_ratio hd_pos lam hge_k
        have ha_le : lam.1 z0 - k ≤ n := by
          have hle : lam.1 z0 ≤ n + k := by
            have := Finset.single_le_sum (f := lam.1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ z0)
            simpa [lam.2] using this
          omega
        have hchoose_le := choose_ratio_le n (lam.1 z0 - k) ha_le k
        have hadd_k : lam.1 z0 - k + k = lam.1 z0 := Nat.sub_add_cancel hge_k
        rw [hadd_k] at hchoose_le
        have hbase_le : ((lam.1 z0 : ℝ) / ((n + k : ℕ) : ℝ)) ≤
            1 - ((r : ℝ) + 1) / ((n : ℝ) + (k : ℝ)) := by
          have hlam_le : (lam.1 z0 : ℝ) ≤ ((n : ℝ) + (k : ℝ)) - ((r : ℝ) + 1) := by
            have : lam.1 z0 + (r + 1) ≤ n + k := by omega
            have hcast : (lam.1 z0 : ℝ) + ((r : ℝ) + 1) ≤ (n : ℝ) + (k : ℝ) := by
              exact_mod_cast this
            linarith
          have hnk_pos : (0 : ℝ) < (n : ℝ) + (k : ℝ) := by positivity
          push_cast
          rw [le_sub_iff_add_le, ← add_div, div_le_one hnk_pos]
          linarith
        have hpow_le : (((lam.1 z0 : ℝ) / ((n + k : ℕ) : ℝ)) ^ k) ≤
            Real.exp (-((k : ℝ) * ((r : ℝ) + 1)) / ((n : ℝ) + (k : ℝ))) := by
          have h1 : (((lam.1 z0 : ℝ) / ((n + k : ℕ) : ℝ)) ^ k) ≤
              (1 - ((r : ℝ) + 1) / ((n : ℝ) + (k : ℝ))) ^ k :=
            pow_le_pow_left₀ (by positivity) hbase_le k
          have h2 : 1 - ((r : ℝ) + 1) / ((n : ℝ) + (k : ℝ)) ≤
              Real.exp (-(((r : ℝ) + 1) / ((n : ℝ) + (k : ℝ)))) := by
            simpa [sub_eq_add_neg, add_comm] using
              Real.add_one_le_exp (-(((r : ℝ) + 1) / ((n : ℝ) + (k : ℝ))))
          have hnonneg : 0 ≤ 1 - ((r : ℝ) + 1) / ((n : ℝ) + (k : ℝ)) := by
            have : (r : ℝ) + 1 ≤ (n : ℝ) + (k : ℝ) := by exact_mod_cast (by omega : r + 1 ≤ n + k)
            have hnk_pos : (0 : ℝ) < (n : ℝ) + (k : ℝ) := by positivity
            rw [sub_nonneg, div_le_one hnk_pos]
            exact this
          have h3 : (1 - ((r : ℝ) + 1) / ((n : ℝ) + (k : ℝ))) ^ k ≤
              (Real.exp (-(((r : ℝ) + 1) / ((n : ℝ) + (k : ℝ))))) ^ k :=
            pow_le_pow_left₀ hnonneg h2 k
          rw [← Real.exp_nat_mul] at h3
          have hexp_eq : (k : ℝ) * -(((r : ℝ) + 1) / ((n : ℝ) + (k : ℝ))) =
              -((k : ℝ) * ((r : ℝ) + 1)) / ((n : ℝ) + (k : ℝ)) := by ring
          rw [hexp_eq] at h3
          exact le_trans h1 h3
        exact le_trans hle_norm (by rw [hnorm_vk, hratio]; exact le_trans hchoose_le hpow_le)
  have ht_le : ((symProj I (n + k) * A₀).trace).re ≤
      c_nk * Real.exp (-((k : ℝ) * ((r : ℝ) + 1)) / ((n : ℝ) + (k : ℝ))) := by
    rw [ht_sum, Complex.re_sum]
    refine le_trans (Finset.sum_le_sum fun lam _ => hterm_le lam) ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hcard_eq : (Fintype.card (TypeClass d (n + k)) : ℝ) = c_nk := by
      simp only [c_nk, d, hlem5_nk.2.2.1]
    rw [hcard_eq]
  have hck_le : c_k ≤ Real.exp ((Fintype.card I : ℝ) * Real.log (k : ℝ)) := by
    have hck_eq : c_k = ((k + d - 1).choose k : ℝ) := by
      simp only [c_k, hlem5_k.2.2.1, hlem5_k.2.2.2, d]
    rw [hck_eq]
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    have hexp_log : Real.exp ((Fintype.card I : ℝ) * Real.log (k : ℝ)) = (k : ℝ) ^ d := by
      rw [mul_comm, Real.exp_mul, Real.exp_log hk_pos, Real.rpow_natCast]
    rw [hexp_log]
    exact choose_le_pow_of_ge_two hk hd_pos
  calc c_k * ((symProj I (n + k) * A₀).trace).re / c_nk
      = c_k * (((symProj I (n + k) * A₀).trace).re / c_nk) := by rw [mul_div_assoc]
    _ ≤ c_k * Real.exp (-((k : ℝ) * ((r : ℝ) + 1)) / ((n : ℝ) + (k : ℝ))) := by
        refine mul_le_mul_of_nonneg_left ?_ hck_pos.le
        rw [div_le_iff₀ hcnk_pos]
        linarith
    _ ≤ Real.exp ((Fintype.card I : ℝ) * Real.log (k : ℝ)) *
          Real.exp (-((k : ℝ) * ((r : ℝ) + 1)) / ((n : ℝ) + (k : ℝ))) :=
        mul_le_mul_of_nonneg_right hck_le (Real.exp_pos _).le
    _ = Real.exp (-((k : ℝ) * ((r : ℝ) + 1)) / ((n : ℝ) + (k : ℝ)) +
          (Fintype.card I : ℝ) * Real.log (k : ℝ)) := by
        rw [← Real.exp_add, add_comm]
