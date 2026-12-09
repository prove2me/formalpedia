-- Prove2me | solution 1 for TomamichelThesis.MinMax.lemma_A_2
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T19:12:19.985266+00:00
-- url     : https://prove2.me/submissions/0350a10f-4a53-45ad-a8c3-075e3d35b140

import Mathlib
import Definitions.hex_67.hex_19.Def_WildeQIT_partialTrace
import Definitions.hex_dd.hex_1e.Def_TomamichelThesis_MinMax_Operators
import Definitions.hex_eb.hex_e4.Def_TomamichelThesis_MinMax_Entropies

open Matrix
open scoped Kronecker ComplexOrder
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder Kronecker

theorem tomA2_quad {m n : Type} [Fintype m] [Fintype n] (C : Matrix m n ℂ) (x : n → ℂ) :
    star x ⬝ᵥ ((Cᴴ * C) *ᵥ x) = ∑ r, ((‖(C *ᵥ x) r‖ ^ 2 : ℝ) : ℂ) := by
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_conjTranspose, star_star]
  simp only [dotProduct, Pi.star_apply]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  rw [Complex.ofReal_pow, ← Complex.conj_mul']
  rfl

/-- `tr_{h'} (Bᴴ B) ⊗ 1 = Gᴴ G` with `G (((r, m), k'), (j, l)) = B r (j, m) [k' = l]`. -/
theorem tomA2_G {h h' : Type} [Fintype h] [Fintype h'] [DecidableEq h] [DecidableEq h']
    (B : Matrix (h × h') (h × h') ℂ) :
    WildeQIT.partialTraceRight (Bᴴ * B) ⊗ₖ (1 : Matrix h' h' ℂ) =
      (Matrix.of fun (p : ((h × h') × h') × h') (q : h × h') =>
        if p.2 = q.2 then B p.1.1 (q.1, p.1.2) else 0)ᴴ *
      (Matrix.of fun (p : ((h × h') × h') × h') (q : h × h') =>
        if p.2 = q.2 then B p.1.1 (q.1, p.1.2) else 0) := by
  ext ⟨i, k⟩ ⟨j, l⟩
  simp only [Matrix.kroneckerMap_apply, WildeQIT.partialTraceRight, Matrix.of_apply,
    Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, Fintype.sum_prod_type]
  by_cases hkl : k = l
  · subst hkl
    simp only [if_true, mul_one]
    have inner : ∀ (r : h × h') (m : h'), ∑ k' : h',
        star (if k' = k then B r (i, m) else 0) * (if k' = k then B r (j, m) else 0) =
        star (B r (i, m)) * B r (j, m) := by
      intro r m
      rw [Finset.sum_eq_single k (fun b _ hb => by simp [hb])
        (fun h => absurd (Finset.mem_univ _) h)]
      simp
    simp only [inner]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    exact Finset.sum_comm
  · simp only [hkl, if_false, mul_zero]
    symm
    refine Finset.sum_eq_zero (fun r _ => Finset.sum_eq_zero (fun _ _ => Finset.sum_eq_zero
      (fun _ _ => Finset.sum_eq_zero (fun k' _ => ?_))))
    by_cases h1 : k' = k
    · subst h1; simp [hkl]
    · simp [h1]

open TomamichelThesis.MinMax in
theorem solution {h h' : Type} [Fintype h] [Fintype h'] [DecidableEq h] [DecidableEq h']
    (M : Matrix (h × h') (h × h') ℂ) (hM : M.PosSemidef) :
    (((Fintype.card h' : ℕ) : ℂ) • (WildeQIT.partialTraceRight M ⊗ₖ (1 : Matrix h' h' ℂ))
      - M).PosSemidef := by
  obtain ⟨B, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hM.nonneg
  rw [Matrix.star_eq_conjTranspose, tomA2_G]
  set G := (Matrix.of fun (p : ((h × h') × h') × h') (q : h × h') =>
        if p.2 = q.2 then B p.1.1 (q.1, p.1.2) else 0) with hG
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
  · refine Matrix.IsHermitian.sub ?_ (Matrix.isHermitian_conjTranspose_mul_self B)
    exact (Matrix.isHermitian_conjTranspose_mul_self G).smul (by simp [IsSelfAdjoint])
  · intro x
    rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul, tomA2_quad,
      tomA2_quad]
    -- the inequality, per row `r` of `B`
    have hBx : ∀ r, (B *ᵥ x) r = ∑ k, (G *ᵥ x) ((r, k), k) := by
      intro r
      simp only [Matrix.mulVec, dotProduct, hG, Matrix.of_apply, Fintype.sum_prod_type]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun j _ => ?_))
      rw [Finset.sum_eq_single k (fun b _ hb => by simp [hb.symm])
        (fun h => absurd (Finset.mem_univ _) h)]
      simp
    have key : ∀ r, ‖(B *ᵥ x) r‖ ^ 2 ≤
        (Fintype.card h' : ℝ) * ∑ m, ∑ k, ‖(G *ᵥ x) ((r, m), k)‖ ^ 2 := by
      intro r
      rw [hBx]
      calc ‖∑ k, (G *ᵥ x) ((r, k), k)‖ ^ 2
          ≤ (∑ k, ‖(G *ᵥ x) ((r, k), k)‖) ^ 2 := by
            gcongr; exact norm_sum_le _ _
        _ ≤ (Fintype.card h' : ℝ) * ∑ k, ‖(G *ᵥ x) ((r, k), k)‖ ^ 2 := by
            have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset h'))
              (f := fun k => ‖(G *ᵥ x) ((r, k), k)‖)
            simpa using this
        _ ≤ (Fintype.card h' : ℝ) * ∑ m, ∑ k, ‖(G *ᵥ x) ((r, m), k)‖ ^ 2 := by
            gcongr with k
            exact Finset.single_le_sum (f := fun k₁ => ‖(G *ᵥ x) ((r, k), k₁)‖ ^ 2)
              (fun _ _ => by positivity) (Finset.mem_univ k)
    have e : ∑ p : ((h × h') × h') × h', ‖(G *ᵥ x) p‖ ^ 2 =
        ∑ r : h × h', ∑ m : h', ∑ k : h', ‖(G *ᵥ x) ((r, m), k)‖ ^ 2 := by
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    have hsum : ∑ r, ‖(B *ᵥ x) r‖ ^ 2 ≤
        (Fintype.card h' : ℝ) * ∑ p : ((h × h') × h') × h', ‖(G *ᵥ x) p‖ ^ 2 := by
      rw [e, Finset.mul_sum]
      exact Finset.sum_le_sum (fun r _ => key r)
    rw [← Complex.ofReal_sum, ← Complex.ofReal_sum, smul_eq_mul, ← Complex.ofReal_natCast,
      ← Complex.ofReal_mul, ← Complex.ofReal_sub]
    exact Complex.zero_le_real.mpr (by linarith)
