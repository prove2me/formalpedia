-- Prove2me | solution 1 for ClassNumberFormula.adjoinRoot_conj
-- status  : ACCEPTED   (prove)
-- author  : @HaZeLnU7
-- created : 2026-11-30T18:59:24.497824+00:00
-- url     : https://prove2.me/submissions/382a355e-5bbf-4227-882b-39b5ae357c72

import Mathlib
import Definitions.hex_9b.hex_14.Def_ClassNumberFormula_Kronecker
import Definitions.hex_7a.hex_59.Def_ClassNumberFormula_FormClassNumber
import Definitions.hex_8e.hex_1c.Def_ClassNumberFormula_FormIdeal
open NumberField NumberField.InfinitePlace
open ClassNumberFormula

namespace HZNorm
open Polynomial

theorem hdeg (m : ℤ) : (X ^ 2 - C (m : ℚ)).natDegree = 2 := by compute_degree!

theorem hf0 (m : ℤ) : (X ^ 2 - C (m : ℚ)) ≠ 0 := by
  intro h; have := hdeg m; rw [h] at this; simp at this

theorem hdim (m : ℤ) : (AdjoinRoot.powerBasis (hf0 m)).dim = 2 := by
  rw [AdjoinRoot.powerBasis_dim, hdeg]

noncomputable def B (m : ℤ) : Module.Basis (Fin 2) ℚ (AdjoinRoot (X ^ 2 - C (m : ℚ))) :=
  (AdjoinRoot.powerBasis (hf0 m)).basis.reindex (finCongr (hdim m))

theorem hB0 (m : ℤ) : B m 0 = 1 := by simp [B]
theorem hB1 (m : ℤ) : B m 1 = AdjoinRoot.root (X ^ 2 - C (m : ℚ)) := by simp [B]

theorem hr2 (m : ℤ) : AdjoinRoot.root (X ^ 2 - C (m : ℚ)) ^ 2 = (m : AdjoinRoot (X ^ 2 - C (m : ℚ))) := by
  have h := AdjoinRoot.mk_self (f := X ^ 2 - C (m : ℚ))
  simp only [map_sub, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C] at h
  rw [sub_eq_zero.mp h]; rfl

theorem decomp (m : ℤ) [Fact (Irreducible (X ^ 2 - C (m : ℚ)))] (z : AdjoinRoot (X ^ 2 - C (m : ℚ))) :
    z = (Rat.cast ((B m).repr z 0) : AdjoinRoot (X ^ 2 - C (m : ℚ))) +
      (Rat.cast ((B m).repr z 1) : AdjoinRoot (X ^ 2 - C (m : ℚ))) * AdjoinRoot.root (X ^ 2 - C (m : ℚ)) := by
  conv_lhs => rw [← (B m).sum_repr z]
  rw [Fin.sum_univ_two, hB0, hB1, Algebra.smul_def, Algebra.smul_def, mul_one,
    eq_ratCast (algebraMap ℚ _), eq_ratCast (algebraMap ℚ _)]

theorem normCoord (m : ℤ) [Fact (Irreducible (X ^ 2 - C (m : ℚ)))] (u v : ℚ) :
    Algebra.norm ℚ ((u : AdjoinRoot (X ^ 2 - C (m : ℚ))) + (v : AdjoinRoot (X ^ 2 - C (m : ℚ))) * AdjoinRoot.root (X ^ 2 - C (m : ℚ))) = u ^ 2 - m * v ^ 2 := by
  have e0 : ((u : AdjoinRoot (X ^ 2 - C (m : ℚ))) + (v : AdjoinRoot (X ^ 2 - C (m : ℚ))) * AdjoinRoot.root (X ^ 2 - C (m : ℚ))) * B m 0 = u • B m 0 + v • B m 1 := by
    rw [hB0, hB1, Algebra.smul_def, Algebra.smul_def]; simp
  have e1 : ((u : AdjoinRoot (X ^ 2 - C (m : ℚ))) + (v : AdjoinRoot (X ^ 2 - C (m : ℚ))) * AdjoinRoot.root (X ^ 2 - C (m : ℚ))) * B m 1 = ((m:ℚ) * v) • B m 0 + u • B m 1 := by
    rw [hB0, hB1, Algebra.smul_def, Algebra.smul_def]; simp
    linear_combination (v : AdjoinRoot (X ^ 2 - C (m : ℚ))) * hr2 m
  erw [Algebra.norm_eq_matrix_det (B m), Matrix.det_fin_two]
  simp only [Algebra.leftMulMatrix_eq_repr_mul, e0, e1, map_add, map_smul, Module.Basis.repr_self]
  simp
  ring

end HZNorm



theorem solution (m : ℤ) [Fact (Irreducible (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)))] :
    ∃ σ : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)) ≃ₐ[ℚ] AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)), σ (AdjoinRoot.root (Polynomial.X ^ 2 - Polynomial.C (m : ℚ))) = -AdjoinRoot.root (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)) ∧
      ∀ z : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)), (Algebra.norm ℚ z : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ))) = z * σ z := by
  let r := AdjoinRoot.root (Polynomial.X ^ 2 - Polynomial.C (m : ℚ))
  have hneg : Polynomial.aeval (-r) (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)) = 0 := by
    simp only [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, neg_sq]
    rw [HZNorm.hr2]; simp
  let φ := AdjoinRoot.liftAlgHom (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)) (Algebra.ofId ℚ _) (-r)
    (by simpa [Polynomial.aeval_def] using hneg)
  have hφr : φ r = -r := AdjoinRoot.liftAlgHom_root _ _ _ _
  have hφφ : φ.comp φ = AlgHom.id ℚ _ := by
    apply AdjoinRoot.algHom_ext
    show φ (φ r) = r
    rw [hφr, map_neg, hφr, neg_neg]
  let σ : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)) ≃ₐ[ℚ] AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)) :=
    AlgEquiv.ofAlgHom φ φ hφφ hφφ
  refine ⟨σ, hφr, ?_⟩
  intro z
  rw [HZNorm.decomp m z, HZNorm.normCoord]
  have hσ : ∀ y, σ y = φ y := fun _ => rfl
  rw [hσ]
  simp only [map_add, map_mul, AlgHom.commutes, hφr]
  have hc : ∀ q : ℚ, φ (q : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ))) = q := fun q => by
    exact map_ratCast φ q
  rw [hc, hc]
  have hφr' : φ (AdjoinRoot.root (Polynomial.X ^ 2 - Polynomial.C (m : ℚ))) = -AdjoinRoot.root (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)) := hφr
  rw [hφr']
  push_cast
  linear_combination ((HZNorm.B m).repr z 1 : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ))) ^ 2 * HZNorm.hr2 m

