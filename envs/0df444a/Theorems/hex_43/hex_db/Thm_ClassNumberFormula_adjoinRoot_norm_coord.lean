-- Prove2me | Theorems.hex_43.hex_db.Thm_ClassNumberFormula_adjoinRoot_norm_coord
-- name    : ClassNumberFormula.adjoinRoot_norm_coord
-- status  : Proved
-- author  : @pageman
-- created : 2026-11-30T14:51:45.636647+00:00
-- url     : https://prove2.me/theorems/43db18f3-c698-57f3-bcb5-d89eb3a7a91b
-- title:
--   The norm in coordinates: $N(u + v\sqrt{m}) = u^2 - m v^2$
-- statement:
--   In the model $K = \mathbb{Q}(\sqrt{m})$, the norm of $u + v\sqrt{m}$
--   is $u^2 - m v^2$. This coordinate formula feeds both the norm-form computation
--   for ideals of forms and the positivity of norms in the imaginary case.
-- source:
--   Gauss correspondence between binary quadratic forms and ideal classes of quadratic fields; see e.g. Cox, Primes of the Form x^2 + ny^2, Ch. 2-3, or Davenport, Multiplicative Number Theory, Ch. 6. Part of the Gap B (forms = classes) tree for Dirichlet's class number formula.

import Mathlib
import Definitions.hex_9b.hex_14.Def_ClassNumberFormula_Kronecker
import Definitions.hex_7a.hex_59.Def_ClassNumberFormula_FormClassNumber
import Definitions.hex_8e.hex_1c.Def_ClassNumberFormula_FormIdeal
open NumberField NumberField.InfinitePlace

namespace ClassNumberFormula

theorem adjoinRoot_norm_coord (m : ℤ) [Fact (Irreducible (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)))] (u v : ℚ) :
    Algebra.norm ℚ ((u : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ))) + (v : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ))) * AdjoinRoot.root (Polynomial.X ^ 2 - Polynomial.C (m : ℚ))) = u ^ 2 - m * v ^ 2 := by sorry

end ClassNumberFormula
