-- Prove2me | Theorems.hex_09.hex_36.Thm_WeilConjectures_TraceFormula_Finiteness_exists_finset_lift
-- name    : WeilConjectures.TraceFormula.Finiteness.exists_finset_lift
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T21:10:03.360603+00:00
-- url     : https://prove2.me/theorems/09361ec4-4830-54f0-91c3-a6fa535f3b10
-- title:
--   One element descends to a subfield
-- statement:
--   For an element $y$ of the integral closure of $L_p[X]$ in $L_p\otimes_LC$, there is a finite $S\subset L_p$ such that $y$ is in the image of `thetaN` for every intermediate field $E\supset S$.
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
variable (Lp : Type) [Field Lp] [Algebra L Lp] (E : Type) [Field E] [Algebra L E] [Algebra E Lp]
  [IsScalarTower L E Lp]

theorem WeilConjectures.TraceFormula.Finiteness.exists_finset_lift (y : integralClosure Lp[X] (BC L C Lp)) :
    ∃ S : Finset Lp, ∀ (E : Type) [Field E] [Algebra L E] [Algebra E Lp] [IsScalarTower L E Lp],
      (S : Set Lp) ⊆ Set.range (algebraMap E Lp) → ∃ z, thetaN L C Lp E z = y := by sorry
