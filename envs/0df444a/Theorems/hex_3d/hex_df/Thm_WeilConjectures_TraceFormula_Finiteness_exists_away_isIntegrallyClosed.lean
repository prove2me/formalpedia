-- Prove2me | Theorems.hex_3d.hex_df.Thm_WeilConjectures_TraceFormula_Finiteness_exists_away_isIntegrallyClosed
-- name    : WeilConjectures.TraceFormula.Finiteness.exists_away_isIntegrallyClosed
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T20:46:30.629835+00:00
-- url     : https://prove2.me/theorems/3ddf0e77-ff04-56c7-a378-892f48a63e27
-- title:
--   Generic smoothness and normality of a domain of finite type
-- statement:
--   For a perfect field $K$ and a finitely generated $K$-domain $A$, there is $a\ne0$ with $A_a$ smooth over $K$ and integrally closed.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option backward.isDefEq.respectTransparency.types false

theorem WeilConjectures.TraceFormula.Finiteness.exists_away_isIntegrallyClosed (K : Type) [Field K] [PerfectField K] (A : Type)
    [CommRing A] [IsDomain A] [Algebra K A] [Algebra.FiniteType K A] :
    ∃ a : A, a ≠ 0 ∧ Algebra.Smooth K (Localization.Away a) ∧
      IsIntegrallyClosed (Localization.Away a) := by sorry
