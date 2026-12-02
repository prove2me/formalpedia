-- Prove2me | Theorems.hex_41.hex_65.Thm_GelfandFomin_case1_first_integral
-- name    : GelfandFomin.case1_first_integral
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-02T10:06:50.471923+00:00
-- url     : https://prove2.me/theorems/416503a9-f784-5cad-ba83-7a8b1fd39dc4
-- title:
--   Case 1: F independent of y gives F_y' = C
-- statement:
--   If $F=F(x,y')$ and Euler's equation $\frac{d}{dx}F_{y'}(x,y'(x))=0$ holds on $[a,b]$, then $F_{y'}(x,y'(x))=F_{y'}(a,y'(a))$ on $[a,b]$.
-- source:
--   I. M. Gelfand and S. V. Fomin, Calculus of Variations (Prentice-Hall 1963; Dover 2000), Ch. 1, Sec. 4.2, Case 1, eq. (16), p. 18

import Mathlib

namespace GelfandFomin
open Set
theorem case1_first_integral {Fp : ℝ → ℝ → ℝ} {y' : ℝ → ℝ} {a b : ℝ}
    (heul : ∀ x ∈ Icc a b, HasDerivAt (fun t => Fp t (y' t)) 0 x) :
    ∀ x ∈ Icc a b, Fp x (y' x) = Fp a (y' a) := by sorry
end GelfandFomin
