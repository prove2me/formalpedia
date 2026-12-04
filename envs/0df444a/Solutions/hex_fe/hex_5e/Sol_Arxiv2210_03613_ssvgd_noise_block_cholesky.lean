-- Prove2me | solution 1 for Arxiv2210_03613.ssvgd_noise_block_cholesky
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-03T20:13:26.324955+00:00
-- url     : https://prove2.me/submissions/8cd592a8-e012-4895-927f-1570660a2ce7

import Mathlib
import Definitions.hex_8e.hex_9a.Def_Arxiv2210_03613_Basic

open MeasureTheory ProbabilityTheory InformationTheory Arxiv2210_03613 Matrix
open scoped RealInnerProductSpace

section M2Helpers

private lemma permP_eq_ite_right {n d : ℕ} (x : Lex (Fin d × Fin n)) (y : Fin n × Fin d) :
    permP n d x y = if y = ((ofLex x).2, (ofLex x).1) then 1 else 0 := by
  unfold permP
  rcases y with ⟨y1, y2⟩
  simp [eq_comm, and_comm]

private lemma permP_eq_ite_left {n d : ℕ} (x : Lex (Fin d × Fin n)) (y : Fin n × Fin d) :
    permP n d x y = if x = toLex (y.2, y.1) then 1 else 0 := by
  unfold permP
  have hiff : ((ofLex x).1 = y.2 ∧ (ofLex x).2 = y.1) ↔ x = toLex (y.2, y.1) := by
    constructor
    · intro ⟨h1, h2⟩
      apply ofLex.injective
      exact Prod.ext h1 h2
    · intro h
      subst h
      exact ⟨rfl, rfl⟩
  simp [hiff]

private lemma permP_transpose_mul_self (n d : ℕ) :
    (permP n d).transpose * permP n d = 1 := by
  ext x z
  simp only [Matrix.mul_apply, Matrix.transpose_apply, permP_eq_ite_left, Matrix.one_apply]
  rw [Finset.sum_eq_single (toLex (x.2, x.1))]
  · simp only [↓reduceIte, one_mul]
    have hiff : toLex (x.2, x.1) = toLex (z.2, z.1) ↔ x = z := by
      constructor
      · intro h
        have h' := toLex.injective h
        exact Prod.ext (congrArg Prod.snd h') (congrArg Prod.fst h')
      · intro h; subst h; rfl
    simp [hiff]
  · intro y _ hy
    simp [hy]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma permP_mul_svgdK_mul_transpose {n d : ℕ}
    (k : (Fin d → ℝ) → (Fin d → ℝ) → ℝ) (m : Fin n → Fin d → ℝ) :
    permP n d * svgdK k m * (permP n d).transpose = blockDK k m := by
  ext x z
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  have hleft : ∀ y : Fin n × Fin d,
      (∑ w : Fin n × Fin d, permP n d x w * svgdK k m w y) =
        svgdK k m ((ofLex x).2, (ofLex x).1) y := by
    intro y
    simp only [permP_eq_ite_right]
    rw [Finset.sum_eq_single ((ofLex x).2, (ofLex x).1)]
    · simp
    · intro w _ hw; simp [hw]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hleft, permP_eq_ite_right]
  rw [Finset.sum_eq_single ((ofLex z).2, (ofLex z).1)]
  · simp [svgdK, blockDK, gramMat]
  · intro y _ hy; simp [hy]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma isLowerCholesky_unique {κ : Type*} [Fintype κ] [LinearOrder κ]
    {L₁ L₂ A : Matrix κ κ ℝ} (h₁ : IsLowerCholesky L₁ A) (h₂ : IsLowerCholesky L₂ A) :
    L₁ = L₂ := by
  suffices h : ∀ j i, L₁ i j = L₂ i j by
    ext i j
    exact h j i
  intro j
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    have h_eq : ∀ i, L₁ i j * L₁ j j = L₂ i j * L₂ j j := by
      intro i
      have hprod : (L₁ * L₁.transpose) i j = (L₂ * L₂.transpose) i j := by
        rw [h₁.1, h₂.1]
      have hsub : ∑ k : κ, (L₁ i k * L₁ j k - L₂ i k * L₂ j k) = 0 := by
        rw [Finset.sum_sub_distrib]
        simpa [Matrix.mul_apply, Matrix.transpose_apply, sub_eq_zero] using hprod
      rw [Finset.sum_eq_single j] at hsub
      · linarith
      · intro k _ hkj
        rcases lt_or_gt_of_ne hkj with hlt | hgt
        · rw [ih k hlt i, ih k hlt j, sub_self]
        · rw [h₁.2.1 j k hgt, h₂.2.1 j k hgt]
          ring
      · intro h; exact absurd (Finset.mem_univ _) h
    have hdiag : L₁ j j = L₂ j j := by
      have hjj := h_eq j
      have h1 := h₁.2.2 j
      have h2 := h₂.2.2 j
      nlinarith
    intro i
    have hi := h_eq i
    rw [hdiag] at hi
    exact mul_right_cancel₀ (ne_of_gt (h₂.2.2 j)) hi

private lemma isLowerCholesky_blockDK {n d : ℕ} (hn : 0 < n)
    (k : (Fin d → ℝ) → (Fin d → ℝ) → ℝ) (m : Fin n → Fin d → ℝ)
    (Lbar : Matrix (Fin n) (Fin n) ℝ) (hLbar : IsLowerCholesky Lbar (gramMat k m)) :
    IsLowerCholesky
      (fun x y : Lex (Fin d × Fin n) =>
        if (ofLex x).1 = (ofLex y).1 then Lbar (ofLex x).2 (ofLex y).2 / Real.sqrt n else 0)
      (blockDK k m) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  let L₀ : Matrix (Lex (Fin d × Fin n)) (Lex (Fin d × Fin n)) ℝ :=
    fun x y => if (ofLex x).1 = (ofLex y).1 then Lbar (ofLex x).2 (ofLex y).2 / Real.sqrt n else 0
  change IsLowerCholesky L₀ (blockDK k m)
  refine ⟨?_, ?_, ?_⟩
  · ext x z
    rw [Matrix.mul_apply]
    simp only [Matrix.transpose_apply]
    simp only [L₀, blockDK]
    rw [← Equiv.sum_comp toLex]
    simp only [ofLex_toLex]
    rw [Fintype.sum_prod_type]
    by_cases hxz : (ofLex x).1 = (ofLex z).1
    · simp only [hxz, ↓reduceIte]
      rw [Finset.sum_eq_single (ofLex z).1]
      · simp only [↓reduceIte]
        have hsum : (∑ b : Fin n,
            (Lbar (ofLex x).2 b / Real.sqrt n) * (Lbar (ofLex z).2 b / Real.sqrt n)) =
            (1 / (n : ℝ)) * ∑ b : Fin n, Lbar (ofLex x).2 b * Lbar (ofLex z).2 b := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [div_mul_div_comm, ← sq, Real.sq_sqrt (le_of_lt hn_pos)]
          ring
        rw [hsum]
        have hLprod : ∑ b : Fin n, Lbar (ofLex x).2 b * Lbar (ofLex z).2 b =
            gramMat k m (ofLex x).2 (ofLex z).2 := by
          simpa [Matrix.mul_apply, Matrix.transpose_apply] using
            congrFun (congrFun hLbar.1 (ofLex x).2) (ofLex z).2
        rw [hLprod]
      · intro a _ ha
        have ha' : (ofLex z).1 ≠ a := Ne.symm ha
        simp [ha']
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [hxz, ↓reduceIte, mul_zero]
      refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
      by_cases hxa : (ofLex x).1 = a
      · have hza : (ofLex z).1 ≠ a := fun h => hxz (hxa.trans h.symm)
        simp [hxa, hza]
      · simp [hxa]
  · intro x y hxy
    simp only [L₀]
    rw [Prod.Lex.lt_iff] at hxy
    rcases hxy with h1 | ⟨h1, h2⟩
    · simp [ne_of_lt h1]
    · simp [h1, hLbar.2.1 _ _ h2]
  · intro x
    simp only [L₀, ↓reduceIte]
    exact div_pos (hLbar.2.2 (ofLex x).2) hsqrt_pos

private lemma adjoint_toEuclideanLin_eq {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (A : Matrix ι κ ℝ) :
    (Matrix.toEuclideanLin A).toContinuousLinearMap.adjoint =
      (Matrix.toEuclideanLin A.transpose).toContinuousLinearMap := by
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro u v
  simp only [LinearMap.coe_toContinuousLinearMap', Matrix.toEuclideanLin, Matrix.toLpLin_apply,
    PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  ring

end M2Helpers

theorem solution {n d : ℕ} (hn : 0 < n)
    (k : (Fin d → ℝ) → (Fin d → ℝ) → ℝ) (m : Fin n → Fin d → ℝ) (hK : (gramMat k m).PosDef)
    (ε : ℝ) (hε : 0 < ε) (Lbar : Matrix (Fin n) (Fin n) ℝ)
    (hLbar : IsLowerCholesky Lbar (gramMat k m)) :
    permP n d * svgdK k m * (permP n d).transpose = blockDK k m ∧
    (∀ L : Matrix (Lex (Fin d × Fin n)) (Lex (Fin d × Fin n)) ℝ,
      IsLowerCholesky L (blockDK k m) ↔
        L = fun x y => if (ofLex x).1 = (ofLex y).1
          then Lbar (ofLex x).2 (ofLex y).2 / Real.sqrt n else 0) ∧
    (∀ L : Matrix (Lex (Fin d × Fin n)) (Lex (Fin d × Fin n)) ℝ,
      IsLowerCholesky L (blockDK k m) →
        (multivariateGaussian (0 : EuclideanSpace ℝ (Lex (Fin d × Fin n))) 1).map
            (fun ξ => Real.sqrt (2 * ε) • Matrix.toEuclideanLin ((permP n d).transpose * L) ξ) =
          ssvgdNoise ε k m) := by
  have h1 : permP n d * svgdK k m * (permP n d).transpose = blockDK k m :=
    permP_mul_svgdK_mul_transpose k m
  have hL0 : IsLowerCholesky
      (fun x y : Lex (Fin d × Fin n) =>
        if (ofLex x).1 = (ofLex y).1 then Lbar (ofLex x).2 (ofLex y).2 / Real.sqrt n else 0)
      (blockDK k m) := isLowerCholesky_blockDK hn k m Lbar hLbar
  refine ⟨h1, ?_, ?_⟩
  · intro L
    constructor
    · intro hL
      exact isLowerCholesky_unique hL hL0
    · intro hEq
      rwa [hEq]
  · intro L hL
    let A : Matrix (Fin n × Fin d) (Lex (Fin d × Fin n)) ℝ :=
      Real.sqrt (2 * ε) • ((permP n d).transpose * L)
    let f : EuclideanSpace ℝ (Lex (Fin d × Fin n)) →L[ℝ] EuclideanSpace ℝ (Fin n × Fin d) :=
      (Matrix.toEuclideanLin A).toContinuousLinearMap
    have hf_apply : (fun ξ : EuclideanSpace ℝ (Lex (Fin d × Fin n)) =>
        Real.sqrt (2 * ε) • Matrix.toEuclideanLin ((permP n d).transpose * L) ξ) = ⇑f := by
      ext ξ i
      simp [f, A, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
    have hAAt : A * A.transpose = (2 * ε) • svgdK k m := by
      have h2ε : 0 ≤ 2 * ε := by linarith
      have hPtP := permP_transpose_mul_self n d
      have hback : (permP n d).transpose * blockDK k m * permP n d = svgdK k m := by
        rw [← h1]
        calc
          (permP n d).transpose * (permP n d * svgdK k m * (permP n d).transpose) * permP n d
              = ((permP n d).transpose * permP n d) * svgdK k m *
                  ((permP n d).transpose * permP n d) := by
                simp only [Matrix.mul_assoc]
          _ = svgdK k m := by rw [hPtP, Matrix.one_mul, Matrix.mul_one]
      calc
        A * A.transpose
            = (Real.sqrt (2 * ε) • ((permP n d).transpose * L)) *
                (Real.sqrt (2 * ε) • (L.transpose * permP n d)) := by
              simp [A, Matrix.transpose_smul, Matrix.transpose_mul]
        _ = (Real.sqrt (2 * ε) * Real.sqrt (2 * ε)) •
              ((permP n d).transpose * (L * L.transpose) * permP n d) := by
              rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
              simp only [Matrix.mul_assoc]
        _ = (2 * ε) • svgdK k m := by
              rw [Real.mul_self_sqrt h2ε, hL.1, hback]
    have hPSD : ((2 * ε) • svgdK k m).PosSemidef := by
      rw [← hAAt]
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.posSemidef_self_mul_conjTranspose A
    rw [hf_apply, multivariateGaussian_zero_one, ssvgdNoise]
    apply IsGaussian.ext
    · simp only [id_eq]
      rw [ContinuousLinearMap.integral_id_map IsGaussian.integrable_id,
        integral_id_stdGaussian, map_zero, integral_id_multivariateGaussian]
    · ext x y
      rw [covarianceBilin_map IsGaussian.memLp_two_id f, covarianceBilin_stdGaussian,
        innerSL_apply_apply, covarianceBilin_multivariateGaussian hPSD,
        adjoint_toEuclideanLin_eq]
      simp only [LinearMap.coe_toContinuousLinearMap', Matrix.toEuclideanLin, Matrix.toLpLin_apply,
        PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
      change (A.transpose *ᵥ y.ofLp) ⬝ᵥ (A.transpose *ᵥ x.ofLp) =
        x.ofLp ⬝ᵥ ((2 * ε) • svgdK k m) *ᵥ y.ofLp
      rw [dotProduct_comm, ← Matrix.vecMul_transpose, Matrix.dotProduct_mulVec,
        Matrix.transpose_transpose, Matrix.vecMul_vecMul, hAAt, Matrix.dotProduct_mulVec]
