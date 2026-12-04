-- Prove2me | Theorems.hex_3e.hex_75.Thm_LefebvreLemmas_geo_rademacher_parallelogram
-- name    : LefebvreLemmas.geo_rademacher_parallelogram
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-04T07:36:32.242541+00:00
-- url     : https://prove2.me/theorems/3e75217d-8b3e-5d13-8f7d-dfb48740b901
-- title:
--   Rademacher parallelogram
-- statement:
--   Let $E$ be a real inner product space and $x_1,\dots,x_n\in E$. Then
--   $$\sum_{\varepsilon\in\{\pm1\}^n}\Big\|\sum_{i=1}^n\varepsilon_i x_i\Big\|^2=2^n\sum_{i=1}^n\|x_i\|^2,$$
--   i.e. $\mathbb E\|\sum_i\varepsilon_ix_i\|^2=\sum_i\|x_i\|^2$ for independent Rademacher signs. For $n=2$ this is the parallelogram law.
--
--   **Attribution.** *Lefebvre's lemmas*, a series of short reusable lemmas formalised in Lean 4.
-- source:
--   Original formalization; folklore (generalized parallelogram law; Hilbert spaces have Rademacher type 2 and cotype 2 with constant 1).

import Mathlib

set_option autoImplicit false

open scoped RealInnerProductSpace

universe u

namespace LefebvreLemmas

/-- Generalized parallelogram law: in a real inner product space, `∑_{ε ∈ {±1}^n} ‖∑ ε_i x_i‖² = 2^n ∑ ‖x_i‖²` (signs encoded by `Bool`). -/
theorem geo_rademacher_parallelogram {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (n : ℕ) (x : Fin n → E) :
    ∑ ε : Fin n → Bool, ‖∑ i, (if ε i then (1 : ℝ) else -1) • x i‖ ^ 2 =
      2 ^ n * ∑ i, ‖x i‖ ^ 2 := by
  sorry

end LefebvreLemmas
