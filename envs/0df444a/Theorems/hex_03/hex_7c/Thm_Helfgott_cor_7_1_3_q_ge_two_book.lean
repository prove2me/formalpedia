-- Prove2me | Theorems.hex_03.hex_7c.Thm_Helfgott_cor_7_1_3_q_ge_two_book
-- name    : Helfgott.cor_7_1_3_q_ge_two_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-09T00:48:50.905114+00:00
-- url     : https://prove2.me/theorems/037c7590-b811-515c-9457-01dfbc885833
-- title:
--   Corollary 7.1.3, moduli q >= 2 (Cor 9.3.3 error term)
-- statement:
--   Let y >= 1e25, 2 <= q <= 300000, χ a primitive Dirichlet character modulo q, and |δ| <= 4*300000/q. Then the twisted sum S_χ(δ/y) = Σ Λ(n)η(n/y)χ(n)e(nδ/y) is bounded by (1e-17 + 4.7e6/√q/√y)·y, with no main term. This is the q >= 2 case of Corollary 7.1.3 of Helfgott's book: the principal term is absent and the bound comes from the explicit error term for primitive characters (Helfgott's Corollary 9.3.3, err933New), using the Platt GRH verification for q <= 3*10^5. It is cited, not re-proved, in this project.
-- source:
--   Helfgott, The Ternary Goldbach Conjecture, Cor. 7.1.3 (q>=2), via Cor. 9.3.3; repo MajorArcs/Cor713.lean

import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Definitions.hex_d8.hex_f2.Def_Helfgott_ArcCounting
import Definitions.hex_d5.hex_b1.Def_Helfgott_etaU
import Definitions.hex_a9.hex_9b.Def_Helfgott_Schar
open MeasureTheory FourierTransform
open scoped BigOperators Classical

namespace Helfgott

theorem cor_7_1_3_q_ge_two_book {y : ℝ} (hy : (1e25 : ℝ) ≤ y) {q : ℕ} [NeZero q] (hq2 : 2 ≤ q)
    (hq : (q : ℝ) ≤ 300000) (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) {δ : ℝ}
    (hδ : |δ| ≤ 4 * 300000 / q) :
    ‖Schar χ (fun n => ((ArithmeticFunction.vonMangoldt n * etaU (n / y) : ℝ) : ℂ)) ((δ / y : ℝ) : AddCircle (1 : ℝ))‖ ≤
      (1e-17 + 4.7e6 / Real.sqrt q / Real.sqrt y) * y := by sorry

end Helfgott
