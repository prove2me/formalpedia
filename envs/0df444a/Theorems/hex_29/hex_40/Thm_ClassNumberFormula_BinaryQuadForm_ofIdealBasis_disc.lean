-- Prove2me | Theorems.hex_29.hex_40.Thm_ClassNumberFormula_BinaryQuadForm_ofIdealBasis_disc
-- name    : ClassNumberFormula.BinaryQuadForm.ofIdealBasis_disc
-- status  : Disproved
-- author  : @pageman
-- created : 2026-11-30T14:52:04.991394+00:00
-- url     : https://prove2.me/theorems/2940acd2-0e5e-523f-a6db-e5cbc3647037
-- title:
--   The form of an oriented ideal basis has discriminant $d$
-- statement:
--   The form attached to an oriented $\mathbb{Z}$-basis of a nonzero ideal
--   of $\mathcal{O}_K$ has discriminant $d = \mathrm{quadDisc}\, m$: its
--   discriminant is the $\mathbb{Q}$-discriminant of the basis divided by
--   $N(I)^2$, the basis discriminant is $(\det e)^2 d$ relative to the integral
--   basis, and orientedness says $\det e = N(I)$.
-- source:
--   Gauss correspondence between binary quadratic forms and ideal classes of quadratic fields; see e.g. Cox, Primes of the Form x^2 + ny^2, Ch. 2-3, or Davenport, Multiplicative Number Theory, Ch. 6. Part of the Gap B (forms = classes) tree for Dirichlet's class number formula.

import Mathlib
import Definitions.hex_9b.hex_14.Def_ClassNumberFormula_Kronecker
import Definitions.hex_7a.hex_59.Def_ClassNumberFormula_FormClassNumber
import Definitions.hex_8e.hex_1c.Def_ClassNumberFormula_FormIdeal
open NumberField NumberField.InfinitePlace

namespace ClassNumberFormula

theorem BinaryQuadForm.ofIdealBasis_disc (m : ℤ) [Fact (Irreducible (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)))]
    (b : Module.Basis (Fin 2) ℤ (𝓞 (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)))))
    {I : Ideal (𝓞 (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ))))} (hI : I ≠ 0) (e : Module.Basis (Fin 2) ℤ I)
    (he : BinaryQuadForm.OrientedBasis m b e) :
    (BinaryQuadForm.ofIdealBasis m e).disc = quadDisc m := by sorry

end ClassNumberFormula
