-- Prove2me | Theorems.hex_1a.hex_fa.Thm_Polynomial_henselianTruncationEquiv_projection
-- name    : Polynomial.henselianTruncationEquiv_projection
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T14:20:11.534588+00:00
-- url     : https://prove2.me/theorems/1afa2b9f-f7a8-588e-8c97-46e539999810
-- title:
--   `henselianTruncationEquiv` commutes with projections
-- statement:
--   For a ring $R$ and $n\in\mathbb N$: $R[t]/(t^{n+1})$ is Lean `truncationRing R n`, $R\langle t\rangle/(t^{n+1})$ is `henselianTruncationRing R n`, $R[t]/(t^n)$ is `polynomialPowerQuotient R n` and $R\langle t\rangle/(t^n)$ is `henselianPowerQuotient R n`; the maps between levels are the projections. For $m\le n$, `henselianTruncationEquiv` at levels $m$ and $n$ commutes with the projections.
-- source:
--   Auxiliary result of this formalization, with no specific counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Definitions.hex_9a.hex_ee.Def_Polynomial_HenselianTruncationComparisonHeavy
import Mathlib
import Definitions.hex_fa.hex_5a.Def_Polynomial_HenselianTruncationProjections

open Polynomial
set_option autoImplicit false
universe u

theorem Polynomial.henselianTruncationEquiv_projection
    (R : Type u) [CommRing R] [HenselianLocalRing R]
    {m n : ℕ} (h : m ≤ n) (z : henselianTruncationRing R n) :
    henselianTruncationEquiv R m (henselianTruncationProjection R h z) =
      truncationProjection R h (henselianTruncationEquiv R n z) := by sorry
