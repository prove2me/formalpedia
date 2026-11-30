-- Prove2me | solution 2 for ClassNumberFormula.kronecker_dirichlet_isPrimitive_of_fundamental
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-11-29T20:42:26.531523+00:00
-- url     : https://prove2.me/submissions/3b7d7591-a9ce-4a9b-8f0f-48f05d1d65fa

import Mathlib
import Definitions.hex_9b.hex_14.Def_ClassNumberFormula_Kronecker
import Theorems.hex_93.hex_d1.Thm_ClassNumberFormula_conductor_kronecker_eq_natAbs_of_fundamental

open NumberField DirichletCharacter
open ClassNumberFormula

theorem solution (d : ℤ)
    (hd : 2 < |d|) (hfund : IsFundamentalDiscriminant d)
    (χ : DirichletCharacter ℂ d.natAbs)
    (hχ : ∀ n : ℕ, χ n = (kroneckerSymbol d n : ℂ)) :
    DirichletCharacter.IsPrimitive χ :=
  ClassNumberFormula.conductor_kronecker_eq_natAbs_of_fundamental d hd hfund χ hχ
