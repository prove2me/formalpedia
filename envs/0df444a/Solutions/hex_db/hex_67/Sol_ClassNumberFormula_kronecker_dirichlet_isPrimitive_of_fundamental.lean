-- Prove2me | solution 1 for ClassNumberFormula.kronecker_dirichlet_isPrimitive_of_fundamental
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-11-29T20:18:40.799161+00:00
-- url     : https://prove2.me/submissions/577e9dff-2feb-44f8-aa92-0eb46a35545f

import Mathlib
import Definitions.hex_9b.hex_14.Def_ClassNumberFormula_Kronecker
import Theorems.hex_93.hex_d1.Thm_ClassNumberFormula_conductor_kronecker_eq_natAbs_of_fundamental

open NumberField DirichletCharacter ClassNumberFormula

theorem solution (d : ℤ)
    (hd : 2 < |d|) (hfund : IsFundamentalDiscriminant d)
    (χ : DirichletCharacter ℂ d.natAbs)
    (hχ : ∀ n : ℕ, χ n = (kroneckerSymbol d n : ℂ)) :
    DirichletCharacter.IsPrimitive χ :=
  conductor_kronecker_eq_natAbs_of_fundamental d hd hfund χ hχ
