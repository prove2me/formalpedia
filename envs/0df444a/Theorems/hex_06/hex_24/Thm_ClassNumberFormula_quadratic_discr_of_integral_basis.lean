-- Prove2me | Theorems.hex_06.hex_24.Thm_ClassNumberFormula_quadratic_discr_of_integral_basis
-- name    : ClassNumberFormula.quadratic_discr_of_integral_basis
-- status  : Proved
-- author  : @pageman
-- created : 2026-11-29T21:22:16.433979+00:00
-- url     : https://prove2.me/theorems/0624089c-0704-56a6-b85f-77265054ba51
-- title:
--   Discriminant of $\mathbb{Q}(\sqrt{m})$ from its integral basis
-- statement:
--   Let $m$ be a squarefree integer, $m \notin \{0, 1\}$, $K = \mathbb{Q}(\sqrt{m})$,
--   and suppose $b$ is an integral basis of $K$ whose elements are $1$ and $\sqrt{m}$
--   (resp. $1$ and $(1+\sqrt{m})/2$) when $m \not\equiv 1 \pmod 4$ (resp. $m \equiv 1 \pmod 4$).
--   Then $\operatorname{disc} K$ is the determinant of the trace form on this basis:
--   $\det \begin{pmatrix} 2 & 0 \\ 0 & 2m \end{pmatrix} = 4m$ in the first case and
--   $\det \begin{pmatrix} 2 & 1 \\ 1 & (1+m)/2 \end{pmatrix} = m$ in the second.
--   This is the computational step that turns an integral basis of a quadratic field
--   into its discriminant.
-- source:
--   Standard algebraic number theory: the discriminant is the determinant of the trace form on any integral basis; see e.g. Marcus, Number Fields, Ch. 2, or Narkiewicz, Ch. 2.

import Mathlib
import Definitions.hex_9b.hex_14.Def_ClassNumberFormula_Kronecker
open NumberField NumberField.InfinitePlace

namespace ClassNumberFormula

theorem quadratic_discr_of_integral_basis (m : ℤ) (hm : Squarefree m) (hm0 : m ≠ 0)
    (hm1 : m ≠ 1) [Fact (Irreducible (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)))]
    (b : Module.Basis (Fin 2) ℤ (𝓞 (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)))))
    (hb0 : (b 0 : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ))) = 1)
    (hb1 : (b 1 : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ))) =
      (if m % 4 = 1 then (1 + AdjoinRoot.root (Polynomial.X ^ 2 - Polynomial.C (m : ℚ))) / 2
       else AdjoinRoot.root (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)))) :
    discr (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ))) = (if m % 4 = 1 then m else 4 * m) := by sorry

end ClassNumberFormula
