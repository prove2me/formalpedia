-- Prove2me | Theorems.hex_44.hex_98.Thm_ClassNumberFormula_discr_eq_four_mul_of_not_one_mod_four_of_finrank_two
-- name    : ClassNumberFormula.discr_eq_four_mul_of_not_one_mod_four_of_finrank_two
-- status  : Proved
-- author  : @pageman
-- created : 2026-11-28T11:23:14.161592+00:00
-- url     : https://prove2.me/theorems/4498a84e-3825-5098-a486-8fc8efb6f151
-- title:
--   Quadratic discriminants $\not\equiv 1\pmod{4}$ are $4m$ with $m\equiv 2,3\pmod{4}$ squarefree
-- statement:
--   Let $K/\mathbb{Q}$ be quadratic with field discriminant $D_K$. If $D_K\not\equiv 1\pmod{4}$, then there exists a squarefree integer $m\equiv 2$ or $3\pmod{4}$ such that $D_K=4m$.
--
--   This is the complementary half of the classical characterisation: when the ring of integers is $\mathbb{Z}[\sqrt{d}]$ for squarefree $d\equiv 2,3\pmod{4}$, one has $D_K=4d$.
--
--   **Formalization Note** Paired with the $D_K\equiv 1\pmod{4}$ squarefree leaf to prove `IsFundamentalDiscriminant (discr K)`.
-- source:
--   Davenport, Multiplicative Number Theory, GTM 74, Ch.6; Marcus, Number Fields, Ch.2 (integral bases of quadratic fields); Wikipedia Fundamental discriminant

import Mathlib
import Definitions.hex_9b.hex_14.Def_ClassNumberFormula_Kronecker
open NumberField

namespace ClassNumberFormula

theorem discr_eq_four_mul_of_not_one_mod_four_of_finrank_two (K : Type*) [Field K] [NumberField K]
    (hK : Module.finrank ℚ K = 2) (h : discr K % 4 ≠ 1) :
    ∃ m : ℤ, discr K = 4 * m ∧ (m % 4 = 2 ∨ m % 4 = 3) ∧ Squarefree m := by sorry

end ClassNumberFormula
