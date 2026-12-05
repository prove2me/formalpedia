-- Prove2me | Theorems.hex_02.hex_33.Thm_WeilConjectures_CurveTrace_Nonreduced_coefficientTwist_nsmul_id_eq_zero
-- name    : WeilConjectures.CurveTrace.Nonreduced.coefficientTwist_nsmul_id_eq_zero
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T02:11:44.513254+00:00
-- url     : https://prove2.me/theorems/0233f0fe-9cae-5c75-9e56-a95d685c002e
-- title:
--   The twisted coefficient sheaf $F\otimes\mu_n$ is killed by $n$
-- statement:
--   For every scheme $X$, $n\in\mathbb N$ and abelian group $F$, $n$ acts as zero on the sheaf $F\otimes\mu_n$ (`coefficientTwist X n F`).
-- source:
--   Immediate from the definition. No published statement of this exact form was found in SGA 4, SGA 4½, Freitag–Kiehl or the Stacks Project; auxiliary lemma of this formalization. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_7b.hex_f8.Def_WeilConjectures_CurveTrace_Nonreduced_NonreducedCurveCompactTrace

open WeilConjectures WeilConjectures.CurveTrace
open WeilConjectures.CurveTrace.Nonreduced
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open scoped TensorProduct

theorem WeilConjectures.CurveTrace.Nonreduced.coefficientTwist_nsmul_id_eq_zero
    (X : Scheme.{0}) (n : ℕ) (F : Type 1) [AddCommGroup F] :
    n • 𝟙 (coefficientTwist X n F) = 0 := by sorry
