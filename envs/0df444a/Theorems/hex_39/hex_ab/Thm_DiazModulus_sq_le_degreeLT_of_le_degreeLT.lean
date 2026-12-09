-- Prove2me | Theorems.hex_39.hex_ab.Thm_DiazModulus_sq_le_degreeLT_of_le_degreeLT
-- name    : DiazModulus.sq_le_degreeLT_of_le_degreeLT
-- status  : Proved
-- author  : @carlok
-- created : 2026-12-09T13:25:06.215998+00:00
-- url     : https://prove2.me/theorems/39abc7f8-1b4e-5ff1-b6eb-907d4bc07ad3
-- title:
--   If F ⊆ P_m, then F² ⊆ P_{2m}
-- statement:
--   For $j \ge 0$, $P_j$ is the space of polynomials of degree at most $j$. $F^2$ is the span of the products $fg$ with $f, g \in F$. Let $k$ be a field, $m \ge 0$ and $F \subseteq P_m$ a subspace. Then $F^2 \subseteq P_{2m}$.
-- source:
--   Standard; the degree bound used in Step 3 of Theorem D (degree 2n − 4) of C. Perassi, research note on configurations in spaces of polynomials (2026). Formal proof: Diaz modulus mission, 9 December 2026 (C. Perassi).

import Mathlib

open Polynomial

namespace DiazModulus

/-- `F ⊆ P_m ⇒ F² ⊆ P_{2m}`. -/
theorem sq_le_degreeLT_of_le_degreeLT {k : Type*} [Field k] (m : ℕ) (F : Submodule k k[X]) (hF : F ≤ degreeLT k (m + 1)) :
    F * F ≤ degreeLT k (2 * m + 1) := by
  sorry

end DiazModulus
