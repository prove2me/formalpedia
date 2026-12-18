-- Prove2me | solution 1 for MixedTomoReduction.lemma_3_7
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T19:57:56.675872+00:00
-- url     : https://prove2.me/submissions/a52a93cd-3bf0-43fc-8c32-d4d86b6bd9ee

import Mathlib
import Definitions.hex_0f.hex_63.Def_MixedTomoReduction_Schur

open Matrix MeasureTheory MixedCloning.Optimal
open scoped Matrix ComplexConjugate ComplexOrder

namespace MixedTomoReduction

lemma l37_permMatrix_one {a : Type} [Fintype a] [DecidableEq a] (n : ℕ) :
    permMatrix (a := a) n 1 = 1 := by
  ext i j
  unfold permMatrix
  rw [Matrix.one_apply]
  by_cases h : i = j
  · rw [if_pos (by subst h; rfl), if_pos h]
  · rw [if_neg (by intro h'; apply h; rw [h']; rfl), if_neg h]

/-- Tensor powers of a PSD matrix are PSD. -/
lemma l37_tensorPower_psd {a : Type} [Fintype a] [DecidableEq a] (ρ : Op a)
    (hρ : ρ.PosSemidef) : ∀ n : ℕ, (tensorPower n ρ).PosSemidef := by
  intro n
  induction n with
  | zero =>
    have h : tensorPower 0 ρ = 1 := by
      ext i j
      have : i = j := Subsingleton.elim _ _
      subst this
      simp [tensorPower]
    rw [h]; exact Matrix.PosSemidef.one
  | succ n ih =>
    have h : tensorPower (n + 1) ρ =
        (Matrix.kroneckerMap (· * ·) (tensorPower n ρ) ρ).submatrix
          (fun i : Word a (n + 1) => ((fun t => i (Fin.castSucc t)), i (Fin.last n)))
          (fun i : Word a (n + 1) => ((fun t => i (Fin.castSucc t)), i (Fin.last n))) := by
      ext i j
      simp [tensorPower, Matrix.kroneckerMap_apply, Fin.prod_univ_castSucc]
    rw [h]
    exact (ih.kronecker hρ).submatrix _

lemma l37_code_inj {n : ℕ} {L : YoungDiagram} (S S' : SYT n L) (h : S.code = S'.code) :
    S = S' := by
  apply Subtype.ext
  funext c
  have := congrFun h c.val
  simp only [SYT.code, dif_pos c.property] at this
  exact Option.some_injective _ this

@[simp] lemma l37_castSYT_self {n : ℕ} {L : YoungDiagram} (h : L = L) (S : SYT n L) :
    castSYT h S = S := rfl

@[simp] lemma l37_castSSYT_self {t : ℕ} {L : YoungDiagram} (h : L = L) (S : SSYT L t) :
    castSSYT h S = S := rfl

lemma l37_schurBlock_same {d n : ℕ} (κ : ∀ L : PartIdx n d, Matrix (SYT n L.val) (SYT n L.val) ℂ)
    (ν : ∀ L : PartIdx n d, Op (SSYT L.val d)) (L : PartIdx n d) (S S' : SYT n L.val)
    (t t' : SSYT L.val d) :
    schurBlock κ ν ⟨L, (S, t)⟩ ⟨L, (S', t')⟩ = κ L S S' * ν L t t' := by
  unfold schurBlock
  rw [dif_pos rfl]
  rfl

lemma l37_schurBlock_ne {d n : ℕ} (κ : ∀ L : PartIdx n d, Matrix (SYT n L.val) (SYT n L.val) ℂ)
    (ν : ∀ L : PartIdx n d, Op (SSYT L.val d)) (x y : SchurIdx d n) (h : ¬ y.1 = x.1) :
    schurBlock κ ν x y = 0 := by
  unfold schurBlock
  rw [dif_neg h]

open Classical in
lemma l37_postWSS_same {d n : ℕ} (T : SchurTransform d n) (ρ : Op (Fin d)) (L : PartIdx n d)
    (S S' : SYT n L.val) (t t' : SSYT L.val d) :
    postWSS T ρ L ⟨L, (S, t)⟩ ⟨L, (S', t')⟩ =
      (if S.code = S'.code then ((specht n L.val : ℂ))⁻¹ else 0) * (schurS T L ρ)⁻¹ *
        T.ν L ρ t t' := by
  unfold postWSS blockQ
  rw [if_pos ⟨rfl, rfl⟩, dif_pos rfl]
  rfl

lemma l37_postWSS_ne {d n : ℕ} (T : SchurTransform d n) (ρ : Op (Fin d)) (L : PartIdx n d)
    (x y : SchurIdx d n) (h : ¬ (x.1 = L ∧ y.1 = L)) : postWSS T ρ L x y = 0 := by
  unfold postWSS
  rw [if_neg h]

end MixedTomoReduction

open MixedTomoReduction

/-- Lemma 3.7 (p. 23): `E_λ[ρ|λ] = U^d_Schur ρ^{⊗n} (U^d_Schur)†`.
Pelecanos, Spilecki, Tang, Wright, arXiv:2511.15806v1. -/
theorem solution (d n : ℕ) (T : SchurTransform d n) (ρ : Op (Fin d))
    (hρ : QAlgorithms.IsDensityMatrix ρ) :
    wssMean T ρ (fun L => postWSS T ρ L) = T.U * tensorPower n ρ * T.U.conjTranspose := by
  classical
  -- `U ρ^{⊗n} U†` in the Schur basis
  have hM : T.U * tensorPower n ρ * T.U.conjTranspose =
      schurBlock (fun L => (1 : Matrix (SYT n L.val) (SYT n L.val) ℂ)) (fun L => T.ν L ρ) := by
    have h := T.duality 1 ρ
    rw [l37_permMatrix_one, Matrix.one_mul] at h
    rw [h]
    congr 1
    funext L
    exact map_one (T.κ L)
  have hPSD : (T.U * tensorPower n ρ * T.U.conjTranspose).PosSemidef :=
    (l37_tensorPower_psd ρ hρ.1 n).mul_mul_conjTranspose_same T.U
  -- every block `ν_λ(ρ)` that occurs is PSD
  have hν : ∀ (L : PartIdx n d) (_ : SYT n L.val), (T.ν L ρ).PosSemidef := by
    intro L S0
    have h1 : T.ν L ρ = (T.U * tensorPower n ρ * T.U.conjTranspose).submatrix
        (fun t : SSYT L.val d => (⟨L, (S0, t)⟩ : SchurIdx d n))
        (fun t : SSYT L.val d => (⟨L, (S0, t)⟩ : SchurIdx d n)) := by
      ext t t'
      rw [hM, Matrix.submatrix_apply, l37_schurBlock_same, Matrix.one_apply_eq, one_mul]
    rw [h1]; exact hPSD.submatrix _
  -- the outcome probabilities `Pr[λ] = dim(λ) s_λ(ρ)`
  have hprob : ∀ L : PartIdx n d,
      wssProb T (tensorPower n ρ) L = (specht n L.val : ℝ) * (schurS T L ρ).re := by
    intro L
    unfold wssProb wssProj
    rw [hM]
    simp only [Matrix.trace, Matrix.diag, Matrix.diagonal_mul]
    rw [Fintype.sum_sigma, Finset.sum_eq_single L]
    · rw [Fintype.sum_prod_type]
      simp only [if_true, one_mul, l37_schurBlock_same, Matrix.one_apply_eq]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, schurS, Matrix.trace,
        Matrix.diag, specht]
      simp
    · intro L' _ hL'
      simp [hL']
    · intro h; exact absurd (Finset.mem_univ L) h
  ext x y
  rw [wssMean, Matrix.sum_apply, Finset.sum_eq_single x.1]
  · obtain ⟨Lx, Sx, Tx⟩ := x
    obtain ⟨Ly, Sy, Ty⟩ := y
    rw [hM, Matrix.smul_apply, hprob]
    by_cases hL : Ly = Lx
    · subst hL
      by_cases hS : Sx = Sy
      · subst hS
        rw [l37_postWSS_same, l37_schurBlock_same, Matrix.one_apply_eq, one_mul, if_pos rfl]
        have hs := (hν Ly Sx).trace_nonneg
        have hs' : (schurS T Ly ρ) = ((schurS T Ly ρ).re : ℂ) := by
          apply Complex.ext
          · simp
          · simp only [Complex.ofReal_im]
            exact (Complex.nonneg_iff.mp hs).2.symm
        have hspecht : (specht n Ly.val : ℂ) ≠ 0 := by
          have : 0 < specht n Ly.val := Fintype.card_pos_iff.mpr ⟨Sx⟩
          exact_mod_cast this.ne'
        by_cases hre : (schurS T Ly ρ).re = 0
        · have hzero : T.ν Ly ρ = 0 := by
            apply ((hν Ly Sx).trace_eq_zero_iff).mp
            have : schurS T Ly ρ = 0 := by rw [hs', hre]; simp
            exact this
          rw [hzero, hre]
          simp
        · rw [Complex.real_smul]
          conv_lhs => rw [hs']
          push_cast
          have hre' : ((schurS T Ly ρ).re : ℂ) ≠ 0 := by exact_mod_cast hre
          field_simp
          simp only [Complex.ofReal_re]
      · have hc : ¬ Sx.code = Sy.code := fun h => hS (l37_code_inj _ _ h)
        rw [l37_postWSS_same, l37_schurBlock_same, Matrix.one_apply_ne hS, if_neg hc]
        simp
    · rw [l37_postWSS_ne _ _ _ _ _ (fun h => hL h.2), l37_schurBlock_ne _ _ _ _ hL, smul_zero]
  · intro L _ hL
    rw [Matrix.smul_apply]
    have : postWSS T ρ L x y = 0 := by
      unfold postWSS
      rw [if_neg]
      intro h
      exact hL h.1.symm
    rw [this, smul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h
