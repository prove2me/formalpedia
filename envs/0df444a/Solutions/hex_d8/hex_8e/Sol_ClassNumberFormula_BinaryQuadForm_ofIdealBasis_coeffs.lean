-- Prove2me | solution 1 for ClassNumberFormula.BinaryQuadForm.ofIdealBasis_coeffs
-- status  : ACCEPTED   (prove)
-- author  : @HaZeLnU7
-- created : 2026-11-30T19:01:48.434158+00:00
-- url     : https://prove2.me/submissions/1af9441d-09a3-4ad3-b156-aeff9659f1f1

import Mathlib
import Definitions.hex_9b.hex_14.Def_ClassNumberFormula_Kronecker
import Definitions.hex_7a.hex_59.Def_ClassNumberFormula_FormClassNumber
import Definitions.hex_8e.hex_1c.Def_ClassNumberFormula_FormIdeal
open NumberField NumberField.InfinitePlace
open ClassNumberFormula



theorem solution (m : ℤ) [Fact (Irreducible (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)))]
    (b : Module.Basis (Fin 2) ℤ (𝓞 (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)))))
    {I : Ideal (𝓞 (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ))))} (e : Module.Basis (Fin 2) ℤ I) :
    (I.absNorm : ℤ) ∣ Algebra.norm ℤ (e 0 : 𝓞 (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)))) ∧
    (I.absNorm : ℤ) ∣ Algebra.norm ℤ ((e 0 : 𝓞 (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)))) + (e 1 : 𝓞 (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)))))
        - Algebra.norm ℤ (e 0 : 𝓞 (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)))) - Algebra.norm ℤ (e 1 : 𝓞 (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)))) ∧
    (I.absNorm : ℤ) ∣ Algebra.norm ℤ (e 1 : 𝓞 (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)))) := by
  have h0 := Ideal.absNorm_dvd_norm_of_mem (e 0).2
  have h1 := Ideal.absNorm_dvd_norm_of_mem (e 1).2
  have h01 := Ideal.absNorm_dvd_norm_of_mem (I.add_mem (e 0).2 (e 1).2)
  exact ⟨h0, (h01.sub h0).sub h1, h1⟩

