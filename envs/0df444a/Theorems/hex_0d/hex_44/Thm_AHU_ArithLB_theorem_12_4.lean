-- Prove2me | Theorems.hex_0d.hex_44.Thm_AHU_ArithLB_theorem_12_4
-- name    : AHU.ArithLB.theorem_12_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T13:00:28.000134+00:00
-- url     : https://prove2.me/theorems/0d44ecde-afa1-5182-8856-1e84cc3f2df8
-- title:
--   Theorem 12.4 — with preconditioning, evaluating an arbitrary $n$th-degree polynomial needs at least $n/2$ multiplications
-- statement:
--   Let $F$ be a field and $n\ge0$. Every computation with respect to $F$ whose inputs are the coefficients $a_0,\dots,a_n$ and the point $x$, and which computes $\sum_{i=0}^n a_ix^i$, has at least $n/2$ multiplication steps in which some operand's value involves $x$; that is, it needs at least $n/2$ multiplications even if the multiplications involving only coefficients are not counted.
--
--   Differences from the source:
--   - reading: "an arbitrary $n$th-degree polynomial" → the general polynomial $\sum_{i=0}^n a_ix^i$ with indeterminate coefficients $a_0,\dots,a_n$ as inputs; reason: a computation that works for every coefficient vector is a computation of the general polynomial (§12.1, p. 429: indeterminates capture "an algorithm which works for an entire class of problems").
--   - reading: "multiplications in computations involving only coefficients are not counted" → a multiplication step is free when neither operand's value involves $x$; the coefficient-only preprocessing happens inside the same computation model (+, −, * over $F$); reason: §12.7 (p. 442) describes preconditioning as getting "for free" all multiplications where neither term involves the variable, and the proof counts the "$m$ multiplication steps involving the unknown $x$".
--   - encoding: $\ge n/2$ → the real inequality $n/2\le$ count; reason: same instances.
-- source:
--   Aho, Hopcroft & Ullman, The Design and Analysis of Computer Algorithms (1974), Theorem 12.4, p. 443

import Mathlib
import Definitions.hex_4a.hex_49.Def_AHU_ArithLB_Computation
import Definitions.hex_f2.hex_bc.Def_AHU_ArithLB_ActiveMulCount
import Definitions.hex_56.hex_81.Def_AHU_ArithLB_Preconditioning

open MvPolynomial

namespace AHU.ArithLB

/-- **Theorem 12.4** (Aho–Hopcroft–Ullman 1974, p. 443). A computation that evaluates the
arbitrary `n`th-degree polynomial `∑_{i=0}^{n} a_i xⁱ` (coefficients `a_0, …, a_n` and the point
`x` are inputs) requires at least `n/2` multiplications, even if multiplications involving only
coefficients (multiplication steps neither of whose operands involves `x`) are not counted. -/
theorem theorem_12_4 {F : Type*} [Field F] (n : ℕ)
    (P : Computation (Fin (n + 1) ⊕ Unit) F)
    (hP : P.Computes (fun _ : Unit => generalPoly F n)) :
    (n : ℝ) / 2 ≤ (P.xMulCount (Set.range Sum.inr) : ℝ) := by sorry
