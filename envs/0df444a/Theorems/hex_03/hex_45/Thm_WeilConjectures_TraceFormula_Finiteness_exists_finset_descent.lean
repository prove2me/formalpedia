-- Prove2me | Theorems.hex_03.hex_45.Thm_WeilConjectures_TraceFormula_Finiteness_exists_finset_descent
-- name    : WeilConjectures.TraceFormula.Finiteness.exists_finset_descent
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T21:10:06.244051+00:00
-- url     : https://prove2.me/theorems/03453c86-362f-5c8f-b878-51197348eb23
-- title:
--   Smoothness and étale boundary descend to a finitely generated subfield
-- statement:
--   Let $L$ be a field, $C$ a smooth $L$-domain with an $L[X]$-algebra structure, $g\in L[X]$ a unit in $C$ such that every element of $C$ becomes integral over $L[X]$ after multiplying by a power of $g$, and $L_p/L$ purely inseparable and perfect. There is a finite $S\subset L_p$ such that for every intermediate field $E\supset S$, the integral closure of $E[X]$ in $E\otimes_LC$ is smooth over $E$ and its quotient by the radical of $g$ is étale over $E$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_c1.hex_49.Def_WeilConjectures_TraceFormula_FinitenessRadGenDescent

open WeilConjectures WeilConjectures.TraceFormula
open WeilConjectures.TraceFormula.Finiteness
open Polynomial TensorProduct
set_option backward.isDefEq.respectTransparency.types false
variable (L : Type) [Field L] (C : Type) [CommRing C] [Algebra L C] [Algebra L[X] C]
  [IsScalarTower L L[X] C]
set_option synthInstance.maxHeartbeats 2000000

theorem WeilConjectures.TraceFormula.Finiteness.exists_finset_descent [IsDomain C] [Algebra.Smooth L C] (g : L[X])
    (hgu : IsUnit (algebraMap L[X] C g))
    (hgi : ∀ c : C, ∃ n : ℕ, IsIntegral L[X] (algebraMap L[X] C g ^ n * c))
    (Lp : Type) [Field Lp] [Algebra L Lp] [IsPurelyInseparable L Lp] [PerfectField Lp] :
    ∃ S : Finset Lp, ∀ (E : Type) [Field E] [Algebra L E] [Algebra E Lp] [IsScalarTower L E Lp],
      (S : Set Lp) ⊆ Set.range (algebraMap E Lp) →
      Algebra.Smooth E (integralClosure E[X] (BC L C E)) ∧
      Algebra.Etale E (integralClosure E[X] (BC L C E) ⧸
        (Ideal.span {algebraMap E[X] (integralClosure E[X] (BC L C E)) (gE L E g)}).radical) := by sorry
