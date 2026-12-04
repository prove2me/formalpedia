-- Prove2me | solution 1 for ClassNumberFormula.BinaryQuadForm.ofIdealBasis_formIdeal
-- status  : ACCEPTED   (prove)
-- author  : @HaZeLnU7
-- created : 2026-12-03T18:52:53.178369+00:00
-- url     : https://prove2.me/submissions/d370d0eb-5757-471e-91fe-cc95074b0bf4

import Mathlib
import Definitions.hex_9b.hex_14.Def_ClassNumberFormula_Kronecker
import Definitions.hex_7a.hex_59.Def_ClassNumberFormula_FormClassNumber
import Definitions.hex_8e.hex_1c.Def_ClassNumberFormula_FormIdeal
import Theorems.hex_dd.hex_e8.Thm_ClassNumberFormula_BinaryQuadForm_norm_formIdeal
import Theorems.hex_cc.hex_9e.Thm_ClassNumberFormula_BinaryQuadForm_beta_eq
open NumberField NumberField.InfinitePlace

open ClassNumberFormula in
theorem solution (m : ℤ) [Fact (Irreducible (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)))]
    (f : BinaryQuadForm) (hf : f.disc = quadDisc m) (ha : 0 < f.a)
    (b : Module.Basis (Fin 2) ℤ (𝓞 (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)))))
    (hb0 : (b 0 : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ))) = 1)
    (hb1 : (b 1 : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ))) = (if m % 4 = 1 then (1 + AdjoinRoot.root (Polynomial.X ^ 2 - Polynomial.C (m : ℚ))) / 2 else AdjoinRoot.root (Polynomial.X ^ 2 - Polynomial.C (m : ℚ))))
    (e : Module.Basis (Fin 2) ℤ (f.formIdeal m hf))
    (he0 : ((e 0 : 𝓞 (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)))) : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ))) = (f.a : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ))))
    (he1 : ((e 1 : 𝓞 (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)))) : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ))) = f.beta m)
    (he : BinaryQuadForm.OrientedBasis m b e) :
    BinaryQuadForm.ofIdealBasis m e = f := by
  classical
  -- the two basis vectors as elements of the ring of integers
  have h0 : ((e 0 : f.formIdeal m hf) : 𝓞 (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)))) = (f.a : 𝓞 (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)))) := by
    apply RingOfIntegers.ext
    rw [he0]; simp
  have h1 : ((e 1 : f.formIdeal m hf) : 𝓞 (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)))) = f.betaSub m hf := by
    apply RingOfIntegers.ext
    rw [he1]; rfl
  -- norms from the norm form
  have n0 := BinaryQuadForm.norm_formIdeal m f hf 1 0
  have n1 := BinaryQuadForm.norm_formIdeal m f hf 0 1
  have n01 := BinaryQuadForm.norm_formIdeal m f hf 1 1
  simp only [one_smul, zero_smul, add_zero, zero_add, BinaryQuadForm.eval] at n0 n1 n01
  -- coordinates relative to the integral basis
  obtain ⟨t, ht⟩ : ∃ t : ℤ, f.beta m = (b 1 : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ))) + (t : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ))) :=
    ⟨_, BinaryQuadForm.beta_eq m f hf b hb0 hb1⟩
  have r0 : ((e 0 : f.formIdeal m hf) : 𝓞 (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)))) = f.a • b 0 := by
    rw [h0]
    apply RingOfIntegers.ext
    simp [hb0]
  have r1 : ((e 1 : f.formIdeal m hf) : 𝓞 (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)))) = t • b 0 + b 1 := by
    apply RingOfIntegers.ext
    rw [he1, ht]
    simp [hb0, add_comm]
  have hnorm : ((f.formIdeal m hf).absNorm : ℤ) = f.a := by
    have he' : Matrix.det (Matrix.of fun i j => b.repr ((e j : f.formIdeal m hf) : 𝓞 (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)))) i) = ((f.formIdeal m hf).absNorm : ℤ) := he
    rw [← he', Matrix.det_fin_two]
    simp only [Matrix.of_apply, r0, r1, map_add, map_smul, Module.Basis.repr_self,
      Finsupp.add_apply, Finsupp.smul_apply, Finsupp.single_apply]
    simp
  have ha0 : f.a ≠ 0 := ha.ne'
  apply BinaryQuadForm.ext
  · show Algebra.norm ℤ ((e 0 : f.formIdeal m hf) : 𝓞 (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)))) / ((f.formIdeal m hf).absNorm : ℤ) = f.a
    rw [h0, hnorm, n0]
    rw [Int.mul_ediv_cancel_left _ ha0]; ring
  · show (Algebra.norm ℤ (((e 0 : f.formIdeal m hf) : 𝓞 (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)))) + ((e 1 : f.formIdeal m hf) : 𝓞 (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ))))) - Algebra.norm ℤ ((e 0 : f.formIdeal m hf) : 𝓞 (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)))) - Algebra.norm ℤ ((e 1 : f.formIdeal m hf) : 𝓞 (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ))))) / ((f.formIdeal m hf).absNorm : ℤ) = f.b
    rw [h0, h1, hnorm, n0, n1, n01]
    rw [show f.a * (f.a * 1 ^ 2 + f.b * 1 * 1 + f.c * 1 ^ 2) - f.a * (f.a * 1 ^ 2 + f.b * 1 * 0 + f.c * 0 ^ 2) - f.a * (f.a * 0 ^ 2 + f.b * 0 * 1 + f.c * 1 ^ 2) = f.a * f.b by ring]
    exact Int.mul_ediv_cancel_left _ ha0
  · show Algebra.norm ℤ ((e 1 : f.formIdeal m hf) : 𝓞 (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)))) / ((f.formIdeal m hf).absNorm : ℤ) = f.c
    rw [h1, hnorm, n1]
    rw [Int.mul_ediv_cancel_left _ ha0]; ring
