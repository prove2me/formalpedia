-- Prove2me | Theorems.hex_42.hex_c7.Thm_DiscreteConvex_IntegralConvexityC_prop_3_22_periodic_local_optimality
-- name    : DiscreteConvex.IntegralConvexityC.prop_3_22_periodic_local_optimality
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-09-27T22:12:41.545846+00:00
-- url     : https://prove2.me/theorems/42c76207-fda8-461b-8b08-9d35af5af87e
-- title:
--   Proposition 3.22 -- local optimality for periodic integrally convex functions
-- statement:
--   For integrally convex $f$ periodic under $z\mapsto z+\mathbf1$: global optimality at $x$ is equivalent to the one-sided local condition $f(x)\le f(x+\chi_Y)$ for all $Y$.
--
--   (Murota, Discrete Convex Analysis, SIAM 2003, DOI 10.1137/1.9780898718508, p.95, Proposition 3.22.)
-- source:
--   Murota, Discrete Convex Analysis, SIAM 2003, DOI 10.1137/1.9780898718508, p.95, Proposition 3.22

import Mathlib
import Definitions.hex_03.hex_57.Def_DiscreteConvex_IntegralConvexityC_IntegrallyConvex
import Definitions.hex_31.hex_33.Def_DiscreteConvex_IntegralConvexityC_DomZ
import Definitions.hex_68.hex_7a.Def_DiscreteConvex_IntegralConvexityC_IndicatorVec

/-!
Murota, *Discrete Convex Analysis*, SIAM 2003, p.95, Proposition 3.22, in
`DiscreteConvex.IntegralConvexityC`.
-/

namespace DiscreteConvex.IntegralConvexityC

/-- **Proposition 3.22.** Let `f : Zⁿ → R∪{+∞}` be integrally convex with `f(z+1) = f(z)` for
all `z`. For `x ∈ dom_Z f`, `f(x) ≤ f(y)` for all `y` iff `f(x) ≤ f(x+χ_Y)` for all
`Y ⊆ \{1,…,n\}`. -/
theorem prop_3_22_periodic_local_optimality {n : ℕ} (f : (Fin n → ℤ) → WithTop ℝ)
    (hic : IntegrallyConvex f) (hper : ∀ z : Fin n → ℤ, f (z + fun _ => (1 : ℤ)) = f z)
    (x : Fin n → ℤ) (hx : x ∈ DomZ f) :
    (∀ y : Fin n → ℤ, f x ≤ f y) ↔
      (∀ Y : Finset (Fin n), f x ≤ f (x + IndicatorVec Y)) := by sorry

end DiscreteConvex.IntegralConvexityC
