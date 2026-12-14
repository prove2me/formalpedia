-- Prove2me | Theorems.hex_30.hex_4f.Thm_GongMSD_example_5_9
-- name    : GongMSD.example_5_9
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T13:25:58.942472+00:00
-- url     : https://prove2.me/theorems/304fd718-df62-5928-880d-779cf2b7f014
-- title:
--   Example 5.9 — the Hermitian curve $y^q+y=x^{q+1}$ has $q^3$ affine points and $\sum_{P\in D}x^iy^j=[i=q^2-1,j=q-1]$
-- statement:
--   For $q=2^t$ ($t\ge1$), the set $D$ of affine $\mathbb F_{q^2}$-rational points of $y^q+y=x^{q+1}$ has $q^3$ elements, and for $0\le i\le q^2-1$, $0\le j\le q-1$: $\sum_{P\in D}\mathrm{ev}_P(x^iy^j)=1$ if $i=q^2-1$, $j=q-1$, and $0$ otherwise (Eq. (114)).
--
--   Differences from the source:
--   - encoding: $q$ (Sec. 5.5: $q=2^s$) → $q=2^t$, $\mathbb F_{q^2}$ = `GaloisField 2 (2t)`; reason: the section's standing assumption
--   - encoding: $\mathrm{ev}_P(x^0)=1$ → $0^0=1$; reason: the constant monomial evaluates to $1$
-- source:
--   Gong, Pattison, Rall, Wills, Magic State Distillation via Codes over Binary Extension Fields, arXiv:2608.09727v1, Example 5.9, p. 49

import Mathlib
import Definitions.hex_d7.hex_c7.Def_GongMSD_Constructions

set_option autoImplicit false

noncomputable section

open Matrix
open scoped BigOperators

namespace GongMSD

open Classical in
/-- **Example 5.9** (trace code of the Hermitian code; arXiv:2608.09727v1, p. 49). For `q = 2^t`, the
set `D` of affine `F_{q²}`-points of `y^q + y = x^{q+1}` has `q³` elements, and for
`0 ≤ i ≤ q² - 1`, `0 ≤ j ≤ q - 1`, `Σ_{P ∈ D} x^i y^j (P) = 1` if `i = q² - 1, j = q - 1` and `0`
otherwise (Eq. (114)). -/
theorem example_5_9 (t : ℕ) (ht : 1 ≤ t) :
    let q := 2 ^ t
    let D := Finset.univ.filter fun p : BinField (2 * t) × BinField (2 * t) => p.2 ^ q + p.2 = p.1 ^ (q + 1)
    D.card = q ^ 3 ∧
      ∀ i j : ℕ, i ≤ q ^ 2 - 1 → j ≤ q - 1 →
        ∑ p ∈ D, p.1 ^ i * p.2 ^ j = if i = q ^ 2 - 1 ∧ j = q - 1 then 1 else 0 := by sorry

end GongMSD
