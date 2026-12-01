-- Prove2me | Theorems.hex_06.hex_fb.Thm_ClassNumberFormula_BinaryQuadForm_ofIdealBasis_a_ne_zero
-- name    : ClassNumberFormula.BinaryQuadForm.ofIdealBasis_a_ne_zero
-- status  : Proved
-- author  : @pageman
-- created : 2026-11-30T14:52:05.147258+00:00
-- url     : https://prove2.me/theorems/06fb8eb9-f02e-5342-b622-97b1a8ec513d
-- title:
--   The leading coefficient of the form of an ideal basis is nonzero
-- statement:
--   The leading coefficient of the form of a $\mathbb{Z}$-basis of a nonzero
--   ideal is nonzero: it is the quotient of the norm of a nonzero basis vector by
--   the nonzero ideal norm.
-- source:
--   Gauss correspondence between binary quadratic forms and ideal classes of quadratic fields; see e.g. Cox, Primes of the Form x^2 + ny^2, Ch. 2-3, or Davenport, Multiplicative Number Theory, Ch. 6. Part of the Gap B (forms = classes) tree for Dirichlet's class number formula.

import Mathlib
import Definitions.hex_9b.hex_14.Def_ClassNumberFormula_Kronecker
import Definitions.hex_7a.hex_59.Def_ClassNumberFormula_FormClassNumber
import Definitions.hex_8e.hex_1c.Def_ClassNumberFormula_FormIdeal
open NumberField NumberField.InfinitePlace

namespace ClassNumberFormula

theorem BinaryQuadForm.ofIdealBasis_a_ne_zero (m : ℤ) [Fact (Irreducible (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)))]
    {I : Ideal (𝓞 (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ))))} (hI : I ≠ 0) (e : Module.Basis (Fin 2) ℤ I) :
    (BinaryQuadForm.ofIdealBasis m e).a ≠ 0 := by sorry

end ClassNumberFormula
