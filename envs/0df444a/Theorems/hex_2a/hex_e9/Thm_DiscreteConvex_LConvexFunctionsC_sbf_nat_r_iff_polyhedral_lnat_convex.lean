-- Prove2me | Theorems.hex_2a.hex_e9.Thm_DiscreteConvex_LConvexFunctionsC_sbf_nat_r_iff_polyhedral_lnat_convex
-- name    : DiscreteConvex.LConvexFunctionsC.sbf_nat_r_iff_polyhedral_lnat_convex
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-09-28T00:38:57.061626+00:00
-- url     : https://prove2.me/theorems/2ae9ce4e-2a4a-4367-9621-b48de7e1f347
-- title:
--   Theorem 7.28 -- sbf_nat_r_iff_polyhedral_lnat_convex
-- statement:
--   **Theorem 7.28** (p.192). For a polyhedral convex function $g:\mathbb R^V\to\mathbb R\cup\{+\infty\}$ with $\operatorname{dom}_{\mathbb R} g\ne\emptyset$, (SBF$^\natural$[R]) is equivalent to polyhedral L$^\natural$-convexity.
--
--   (Murota, Discrete Convex Analysis, SIAM 2003, DOI 10.1137/1.9780898718508, p.192, Theorem 7.28.)
-- source:
--   Murota, Discrete Convex Analysis, SIAM 2003, DOI 10.1137/1.9780898718508, p.192, Theorem 7.28

import Mathlib
import Definitions.hex_65.hex_81.Def_DiscreteConvex_LConvexFunctionsC_DomR
import Definitions.hex_d6.hex_f2.Def_DiscreteConvex_LConvexFunctionsC_SBFNatR
import Definitions.hex_4a.hex_e5.Def_DiscreteConvex_LConvexFunctionsC_LNaturalConvexR

namespace DiscreteConvex.LConvexFunctionsC

open Classical
open scoped Pointwise
variable {V : Type*} [Fintype V] [DecidableEq V]
/-- Theorem 7.28 (p.192). For a polyhedral convex function, (SBF♮[R]) is equivalent to polyhedral
L♮-convexity. -/
theorem sbf_nat_r_iff_polyhedral_lnat_convex (g : (V → ℝ) → WithTop ℝ) (hdom : (DomR g).Nonempty) :
    SBFNatR g ↔ LNaturalConvexR g := by sorry

end DiscreteConvex.LConvexFunctionsC
