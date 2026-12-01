-- Prove2me | solution 1 for ClassNumberFormula.BinaryQuadForm.norm_formIdeal
-- status  : ACCEPTED   (prove)
-- author  : @HaZeLnU7
-- created : 2026-11-30T19:00:59.4771+00:00
-- url     : https://prove2.me/submissions/740b50f9-54d6-413c-8bd1-bf2cd36367be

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



theorem solution (m : ℤ) [Fact (Irreducible (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)))]
    (f : BinaryQuadForm) (hf : f.disc = quadDisc m) (x y : ℤ) :
    Algebra.norm ℤ (x • (f.a : 𝓞 (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)))) + y • f.betaSub m hf) =
      f.a * f.eval x y := by
  have hd := hf
  simp only [BinaryQuadForm.disc, quadDisc] at hd
  set K := AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ))
  set v : ℚ := if m % 4 = 1 then (y : ℚ) / 2 else (y : ℚ) with hv
  have hcoe : (((x • (f.a : 𝓞 K) + y • f.betaSub m hf : 𝓞 K)) : K) =
      (Rat.cast ((x : ℚ) * f.a + y * f.b / 2) : K) + (Rat.cast v : K) * AdjoinRoot.root (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)) := by
    have hb : algebraMap (𝓞 K) K (f.betaSub m hf) = f.beta m := rfl
    have hc : ∀ z : 𝓞 K, (z : K) = algebraMap (𝓞 K) K z := fun _ => rfl
    rw [hc, map_add, map_zsmul, map_zsmul, hb, show algebraMap (𝓞 K) K (f.a : 𝓞 K) = (f.a : K) from map_intCast _ _, zsmul_eq_mul, zsmul_eq_mul]
    unfold BinaryQuadForm.beta quadSqrtD
    rw [hv]
    split_ifs <;> push_cast <;> ring
  have key : ((Algebra.norm ℤ (x • (f.a : 𝓞 K) + y • f.betaSub m hf) : ℤ) : ℚ) = ((f.a * f.eval x y : ℤ) : ℚ) := by
    rw [Algebra.coe_norm_int, hcoe, HZNorm.normCoord]
    simp only [BinaryQuadForm.eval, hv]
    push_cast
    split_ifs with h
    · rw [if_pos h] at hd
      have hd' : (f.b : ℚ) ^ 2 - 4 * f.a * f.c = m := by exact_mod_cast hd
      linear_combination ((y : ℚ) ^ 2 / 4) * hd'
    · rw [if_neg h] at hd
      have hd' : (f.b : ℚ) ^ 2 - 4 * f.a * f.c = 4 * m := by exact_mod_cast hd
      linear_combination ((y : ℚ) ^ 2 / 4) * hd'
  exact_mod_cast key

