-- Prove2me | Theorems.hex_16.hex_b5.Thm_IdentifyControl_example_3_8
-- name    : IdentifyControl.example_3_8
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T20:55:03.636556+00:00
-- url     : https://prove2.me/theorems/16b50f55-5cae-53a7-ba52-99db02abfda1
-- title:
--   Example 3.8 (corrected: set-builder typo) — an identifying set that is not controlling for linear costs
-- statement:
--   Let $E=\{1,2,3\}$ and $X=\{(0,0,0),(0,1,1),(1,0,2),(1,1,3)\}=\{x\in\mathbb Z^E: x_1,x_2\in\{0,1\},\ x_3=2x_1+x_2\}$. Then $S=\{3\}$ is identifying for $X$, but $S$ is not controlling for $(X,\mathcal C)$ when $\mathcal C$ is the set of all linear functions.
--
--   (The paper prints the set-builder condition as $x_3=x_1+2x_2$, which describes $\{(0,0,0),(0,1,2),(1,0,1),(1,1,3)\}$ and contradicts the printed list; the list is the one the example's argument uses, so the condition is corrected to $x_3=2x_1+x_2$.)
--
--   (The paper's witness $c(x)=x_1-x_2+x_3$ with target $(0,0,0)$ does not refute controllability, since $\gamma=0$ makes $(0,0,0)$ optimal; the claim holds with, e.g., $c(x)=-x_2$ and target $(1,0,2)$, which force $\gamma\le-1$ and $\gamma\ge1$. Only the claim is stated.)
--
--   Differences from the source:
--   - correction: X = {x ∈ ℤ^E : x₁, x₂ ∈ {0,1}, x₃ = x₁ + 2x₂} = {(0,0,0), (0,1,1), (1,0,2), (1,1,3)} → X is the explicit four-point list, stated equal to {x : x₁, x₂ ∈ {0,1}, x₃ = 2x₁ + x₂}; reason: the printed set-builder condition gives (0,1,2) and (1,0,1), so the printed equality is false; the example's argument uses the listed points x⁽²⁾ = (0,1,1), x⁽⁴⁾ = (1,1,3), so the list is authoritative and the condition's coefficients are swapped (with the printed condition the claim also holds, by swapping x₁ and x₂)
--   - encoding: E = {1, 2, 3}, S = {3}, X ⊆ ℤ^E → E = Fin 3 with coordinates 0, 1, 2, S = {2}, X ⊆ ℝ^{Fin 3} (integrality follows from the constraints); reason: Lean indexing; same set
--   - encoding: cost functions c : X → ℝ and tolls γ ∈ ℝ^S → functions (E → ℝ) → ℝ of which only the values on X are used, and γ : E → ℝ of which only the coordinates in S enter the objective; reason: every function on X extends to ℝ^E and every class used depends only on values on X; same instances
-- source:
--   Klimm and Matuschke, When to Identify Is to Control: On the Controllability of Combinatorial Optimization Problems, arXiv:2602.16311v1, Example 3.8, p. 9 (PDF 10)

import Mathlib
import Definitions.hex_c0.hex_49.Def_IdentifyControl_Controlling

set_option autoImplicit false

namespace IdentifyControl

/-- **Example 3.8** (identifying set that is not controlling; Klimm and Matuschke,
arXiv:2602.16311v1, Example 3.8, p. 9 (PDF 10)). Let `E = {1, 2, 3}` and
`X = {(0,0,0), (0,1,1), (1,0,2), (1,1,3)} = {x ∈ ℤ^E : x₁, x₂ ∈ {0, 1}, x₃ = 2x₁ + x₂}`.
Then `S = {3}` is identifying for `X` but not controlling for `(X, C)` when `C` is the set of all
linear functions.

**Formalization Note** `E = {1, 2, 3}` is `Fin 3` with coordinates `0, 1, 2`, so `S = {3}` is
`{2}`. Source correction (typo): the page prints the set-builder condition `x₃ = x₁ + 2x₂`, which
gives the points `(0,1,2)` and `(1,0,1)`, not the listed `(0,1,1)` and `(1,0,2)`; the printed
equality of the two descriptions is false. The example's argument uses the listed points
(`x⁽²⁾ = (0,1,1)`, `x⁽⁴⁾ = (1,1,3)`), so `X` is the explicit list and the set-builder condition is
corrected to `x₃ = 2x₁ + x₂`, which makes the two descriptions equal. (With the printed condition
the example's claim holds as well, by the symmetry swapping `x₁` and `x₂`.) The integrality
`x ∈ ℤ^E` follows from the other constraints and is not written separately. The paper's witness
(`c(x) = x₁ − x₂ + x₃` with target `(0, 0, 0)`) does not work (`γ = 0` makes `(0,0,0)` optimal);
the claim itself is true (e.g. `c(x) = −x₂` with target `(1, 0, 2)` forces `γ ≤ −1` and `γ ≥ 1`),
and only the claim is stated. -/
theorem example_3_8 :
    let X : Set (Fin 3 → ℝ) := {![0, 0, 0], ![0, 1, 1], ![1, 0, 2], ![1, 1, 3]}
    X = {x | (x 0 = 0 ∨ x 0 = 1) ∧ (x 1 = 0 ∨ x 1 = 1) ∧ x 2 = 2 * x 0 + x 1} ∧
      IsIdentifying X {2} ∧ ¬ IsControlling X linearCosts {2} := by sorry

end IdentifyControl
